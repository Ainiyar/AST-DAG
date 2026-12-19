use std::collections::HashSet;
use std::{
    fs,
    io::{BufRead, BufReader, Read, Write},
    path::{Path, PathBuf},
    process::{Child, ChildStdin, ChildStdout, Command, Stdio},
};

use tree_sitter::{InputEdit, Point};

pub enum BlobStore {
    Files(PathBuf),
    Git(GitBlobs),
    Joined {
        sources: Vec<BlobStore>,
        locations: Vec<(usize, usize)>,
    },
}

pub struct GitBlobs {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
    shas: Vec<String>,
}

impl BlobStore {
    pub fn open(input: &Path) -> Self {
        let members = input.join("blob-members.txt");
        if members.is_file() {
            let sources = fs::read_to_string(members)
                .unwrap()
                .lines()
                .map(|member| Self::open(&input.join(member)))
                .collect();
            let locations = fs::read_to_string(input.join("blob-locations.tsv"))
                .unwrap()
                .lines()
                .map(|row| {
                    let (source, blob) = row.split_once('\t').unwrap();
                    (source.parse().unwrap(), blob.parse().unwrap())
                })
                .collect();
            return Self::Joined { sources, locations };
        }
        let blobs = input.join("blobs");
        if blobs.is_dir() {
            return Self::Files(blobs);
        }
        let repo = fs::read_to_string(input.join("git-source.txt")).unwrap();
        let shas = fs::read_to_string(input.join("blob-shas.txt")).unwrap();
        let mut child = Command::new("git")
            .args([
                "-C",
                repo.trim_end(),
                "-c",
                "core.deltaBaseCacheLimit=4m",
                "-c",
                "core.packedGitLimit=16m",
                "-c",
                "core.packedGitWindowSize=4m",
                "cat-file",
                "--batch",
            ])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let stdin = child.stdin.take().unwrap();
        let stdout = BufReader::new(child.stdout.take().unwrap());
        Self::Git(GitBlobs {
            child,
            stdin,
            stdout,
            shas: shas.lines().map(str::to_owned).collect(),
        })
    }

    pub fn read(&mut self, id: usize) -> Vec<u8> {
        match self {
            Self::Files(path) => fs::read(path.join(id.to_string())).unwrap(),
            Self::Git(store) => store.read(id),
            Self::Joined { sources, locations } => {
                let (source, blob) = locations[id];
                sources[source].read(blob)
            }
        }
    }
}

impl GitBlobs {
    fn read(&mut self, id: usize) -> Vec<u8> {
        let wanted = &self.shas[id];
        writeln!(self.stdin, "{wanted}").unwrap();
        self.stdin.flush().unwrap();
        let mut line = String::new();
        self.stdout.read_line(&mut line).unwrap();
        let mut fields = line.split_ascii_whitespace();
        assert_eq!(fields.next(), Some(wanted.as_str()));
        assert_eq!(
            fields.next(),
            Some("blob"),
            "Git blob {wanted} is unavailable"
        );
        let size: usize = fields.next().unwrap().parse().unwrap();
        let mut contents = vec![0; size];
        self.stdout.read_exact(&mut contents).unwrap();
        let mut terminator = [0];
        self.stdout.read_exact(&mut terminator).unwrap();
        assert_eq!(terminator, [b'\n']);
        contents
    }
}

impl Drop for GitBlobs {
    fn drop(&mut self) {
        // The batch process is private to this reader. No persistent Git state is changed.
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

fn point(source: &[u8], at: usize) -> Point {
    let before = &source[..at];
    let last_line = before.iter().rposition(|&c| c == b'\n');
    let column = last_line.map_or(at, |line| at - line - 1);
    Point::new(before.iter().filter(|&&c| c == b'\n').count(), column)
}

pub fn edit(previous: &[u8], current: &[u8]) -> InputEdit {
    let prefix = previous
        .iter()
        .zip(current)
        .take_while(|(a, b)| a == b)
        .count();
    let suffix = previous[prefix..]
        .iter()
        .rev()
        .zip(current[prefix..].iter().rev())
        .take_while(|(a, b)| a == b)
        .count();
    let old_end = previous.len() - suffix;
    let new_end = current.len() - suffix;
    InputEdit {
        start_byte: prefix,
        old_end_byte: old_end,
        new_end_byte: new_end,
        start_position: point(previous, prefix),
        old_end_position: point(previous, old_end),
        new_end_position: point(current, new_end),
    }
}

pub struct Revision {
    pub commit: String,
    pub updates: Vec<(usize, Option<usize>)>,
}

pub struct Workload {
    pub files: usize,
    pub sources: Vec<Vec<u8>>,
    pub versions: Vec<Revision>,
}

impl Workload {
    pub fn read(input: &Path) -> Self {
        Self::read_with_sources(input, true)
    }

    pub fn read_with_sources(input: &Path, load: bool) -> Self {
        let manifest = fs::read_to_string(input.join("timeline.tsv")).unwrap();
        let mut lines = manifest.lines();
        let (files, blobs) = lines.next().unwrap().split_once('\t').unwrap();
        let files = files.parse().unwrap();
        let mut store = load.then(|| BlobStore::open(input));
        let sources = (0..blobs.parse().unwrap())
            .map(|id: usize| store.as_mut().map_or_else(Vec::new, |store| store.read(id)))
            .collect();
        let mut versions = Vec::<Revision>::new();
        for line in lines {
            let (tag, rest) = line.split_once('\t').unwrap();
            if tag == "C" {
                versions.push(Revision {
                    commit: rest.into(),
                    updates: Vec::new(),
                });
            } else {
                let (path, blob) = rest.split_once('\t').unwrap();
                let blob = (blob != "-").then(|| blob.parse().unwrap());
                versions
                    .last_mut()
                    .unwrap()
                    .updates
                    .push((path.parse().unwrap(), blob));
            }
        }
        Self {
            files,
            sources,
            versions,
        }
    }

    pub fn head_blobs(&self) -> HashSet<usize> {
        let mut files = vec![None; self.files];
        for revision in &self.versions {
            for &(file, blob) in &revision.updates {
                files[file] = blob;
            }
        }
        files.into_iter().flatten().collect()
    }
}
