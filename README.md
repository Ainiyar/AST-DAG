# Which Files Need Reanalysis When a Tree-sitter Query Changes?

Replication files only. Manuscripts are excluded. Keep all three evidence archives compressed for offline checks.

## Release v1.0.0

Ainiyaer Xilali and Yutian Chen, Fudan University

Start with the three offline checks below from the repository root. No benchmark execution is required. For a fresh replay, see the instructions below and MEASUREMENTS.md. External Git histories and build dependencies are not bundled.

The source/ directory mirrors Rust sources from measurements.zip (engine and lex) and extension.zip (pyengine) for browsing. Use the archived trees for replay. Historical host paths in logs and repository lists use /home/user/ as a placeholder. Adjust local paths for fresh runs. Checksums reflect the public archive. The original signed streams were not retained; see MEASUREMENTS.md for the recorded evidence.

## Verify

Run the following commands from the directory containing this README with Python 3.10 or newer, assertions enabled. The first three commands use the standard library. They check the recorded measurements without contacting a server or running the benchmarks.

~~~sh
python -B check_tables.py AST-DAG-R3.zip
python -B verify_new.py
python -B study6.py

~~~

For the figure sources use Python with Matplotlib. Run the following scripts from the same directory.

~~~sh
python -B figures/design.py
python -B figures/replay.py
python -B figures/experiments.py
python -B figures/cost.py
~~~

| Manuscript figures | Source |
|---|---|
| 1 | design.py |
| 3 | replay.py |
| 4 and 6 | experiments.py |
| 7 | cost.py |
| 2, 5, 8, 9, 10 and 11 | Earlier archive figures 1, 3, 6, 4, 5 and 7, respectively |

## Evidence map

| File | What it contains |
|---|---|
| AST-DAG-R3.zip | Original Java measurements, source trees, input manifests and the first verification suite. Its own README covers the historical experiments. |
| measurements.zip | The Netty, Helix, order, overlap, bitmap, token and supertype experiments. See MEASUREMENTS.md for the exact jobs and build commands. |
| extension.zip | The Java prefix and method-call studies, Python source and query manifests, Rust source for Python, generated Java files, all process receipts and scheduled orders, and the serial checks. |
| study/cost_shares.csv | Per-rotation numerator, denominator, percentage and signed remainder for Table 3. |
| study/java_paths.csv | The mutually exclusive classifications of the 72 Java pairs in Table 2. |
| study/python_paths.csv, study/python_probe.csv | Execution routes in the Python release study and timing pairs for Table 7. |
| study/trials.csv, study/serial.csv | All measured arms in the new comparisons before and after the serial follow-up. Per-request traces are in extension.zip. |
| study/new_*.csv | Derived results for the experiments in measurements.zip. |

In the Java classification, a native tree route takes priority. For whole-shard fallback, inspect auxiliary text and branch plans first, then compare the residual bytes. This order assigns each edit to one group. Several conditions may apply. The measured route takes precedence over the labels. The groups describe the checks in the executor. A difference in compiled text alone does not establish a change in meaning.

The cost share for each rotation is baseline edit time divided by baseline session time. The saving is the within-rotation difference of process times divided by baseline session time. The remainder is the difference of process times after removing the measured edit time on each side. Ratio-of-median comparisons in the text and medians of paired ratios in Table 3 have distinct denominators.

## Extension design

Each comparison starts a fresh process. The output for every request has its own digest and counts. The complete signed stream also has a digest. The runner removes the signed data after recording these measures. The offline check compares receipts. Fresh execution regenerates the output for independent comparison.

| Schedule | Processes compared | Requests checked | Native orders |
|---|---:|---:|---:|
| prefix.json | 144 | 736 | 18 |
| density.json | 128 | 1,024 | 8 |
| probe_plan.json | 48 | 240 | 3 |
| tags_plan.json | 48 | 864 | 3 |
| serial.json | 176 | 1,112 | Reuses the same reference orders |
| Total | 544 | 3,976 | 32 |

F is the incoming-edge bitmap, TT the L2 path hit, TP the L2 local difference and P the L2 shared pass. O is the full native reference. Within a timing block, processes rotate across different physical cores. Serial jobs alternate execution order on a single core. The figures report the designated series, including the longest observed rotations. Process seconds have 0.01 s resolution. The method-call study sums the eight higher-resolution request timers for each run. Fresh measurements depend on the host.

- Ap1, Ap2, Ap4, Ap5, Ap6, Ap10 and Ap14 are Spoon prefixes. Hp uses the same lengths on Checkstyle.
- Aprare and Apwide use edits 1 and 5 or 1 and 6. Hprare and Hpwide use 1 and 3 or 1 and 5. We chose the second requests using the earlier bitmap traces.
- calls0, calls1, calls4, calls8, calls16, calls32, calls64 and calls128 differ in the number of files with a call. Each job contains four add/remove cycles.
- fl, pt and rq stand for Flask, pytest and Requests. The suffix tags denotes the 18 compilable query pairs from numeric release tags, and probe denotes five controlled requests. The tag study does not assume that a release difference is one commit. The ten paths and the exact tag-to-commit mapping are in releases.json. history.json contains the 23 changed pairs with both endpoints present. Running releases.py against future tags would change this sample.
- The Python driver uses the original compiler's dataset selector internally. It binds both the compiler and the visibility check to tree-sitter-python. The Rust service uses the Python grammar in the editor-service entry point. The versioned queries and the generated method-call files are included.

## Fresh extension runs

Use Linux with Git, GNU time, taskset, Python 3.10+ and Cargo. The recorded compiler was rustc 1.100.1. Extract the two engine directories only, keeping the original ZIP files beside replay6.py.

~~~sh
python3 -c "import zipfile; z=zipfile.ZipFile('measurements.zip'); z.extractall('engines',[f for f in z.namelist() if f.startswith('engine/')])"
python3 -c "import zipfile; z=zipfile.ZipFile('extension.zip'); z.extractall('engines',[f for f in z.namelist() if f.startswith('pyengine/')])"
cargo build --release --locked --manifest-path engines/engine/Cargo.toml --target-dir java-out --features phase9-service --bin java-rewrite
cargo build --release --locked --manifest-path engines/pyengine/Cargo.toml --target-dir python-out --features phase9-service --bin java-rewrite
python3 -B replay6.py calls4 --exe java-out/release/java-rewrite --output run-calls
python3 -B replay6.py Aprare --repos /path/to/repos --exe java-out/release/java-rewrite --output run-spoon
python3 -B replay6.py rqprobe --repos /path/to/repos --exe python-out/release/java-rewrite --output run-python
python3 -B replay6.py rqtags --repos /path/to/repos --exe python-out/release/java-rewrite --output run-releases
~~~

Each output path must be new. The helper reads only the indicated inputs, runs the native reference, checks the reference against the archive, and tests each arm once. Add --full for the parallel rotations of one job or --serial for its recorded single-core follow-up. Cores are mapped to the available affinity set. The original launchers and JSON plans preserve the order across jobs.

Real replays use local Git repositories under the names spoon (INRIA/spoon), checkstyle (checkstyle/checkstyle), flask (pallets/flask), pytest (pytest-dev/pytest) and requests (psf/requests). Only the clone for a selected job is needed. Use complete clones containing the listed Git objects. The Python revisions and blob lists are in pyinputs.json and the three project folders. Full project histories, third-party dependency caches and executables are external. Recompiling query inputs separately uses Python tree-sitter 0.25.2, tree-sitter-java 0.23.5 and tree-sitter-python 0.25.0. No grammar bindings are needed for the offline checks.
