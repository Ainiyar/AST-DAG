use std::{collections::BTreeMap, fs, path::Path, time::Instant};

use tree_sitter::{Language, Parser};

use crate::{
    rewrite_index::{Dag, Symbols},
    service_memory,
    workload::Workload,
};

pub fn run(args: &[String]) {
    assert_eq!(args.len(), 2, "shape-pool REPOSITORIES MODE");
    let mode = args[1].as_str();
    assert!(matches!(mode, "shard" | "repository" | "shared"));
    let manifests = fs::read_to_string(&args[0]).unwrap();
    let language: Language = tree_sitter_java::LANGUAGE.into();
    let mut parser = Parser::new();
    parser.set_language(&language).unwrap();
    let baseline = service_memory::live();
    service_memory::reset_peak();
    let mut pools = BTreeMap::<String, (Dag, Symbols)>::new();
    println!("shard\tpool\tblobs\tshape_inserts\tlayout_inserts\tparse_s\tingest_s\tread_s");
    for line in manifests.lines() {
        let (shard, input) = line.split_once('\t').unwrap();
        let key = match mode {
            "shard" => shard,
            "repository" => shard.split('/').next().unwrap(),
            _ => "shared",
        };
        let start = Instant::now();
        let corpus = Workload::read_with_sources(Path::new(input), true);
        let read_s = start.elapsed().as_secs_f64();
        let (pool, symbols) = pools.entry(key.to_owned()).or_default();
        let (shapes_before, layouts_before) = pool.size();
        let mut parse_s = 0.0;
        let mut ingest_s = 0.0;
        for source in &corpus.sources {
            let start = Instant::now();
            let tree = parser.parse(source, None).unwrap();
            parse_s += start.elapsed().as_secs_f64();
            let start = Instant::now();
            pool.push_syntax(&tree, symbols);
            ingest_s += start.elapsed().as_secs_f64();
        }
        let (shapes, layouts) = pool.size();
        println!(
            "{shard}\t{key}\t{}\t{}\t{}\t{parse_s:.9}\t{ingest_s:.9}\t{read_s:.9}",
            corpus.sources.len(),
            shapes - shapes_before,
            layouts - layouts_before
        );
    }
    let (shapes, layouts) = pools
        .values()
        .map(|(dag, _)| dag.size())
        .fold((0, 0), |(a, b), (x, y)| (a + x, b + y));
    let live = service_memory::live().saturating_sub(baseline);
    let peak = service_memory::peak().saturating_sub(baseline);
    std::hint::black_box(&pools);
    eprintln!(
        "mode={mode}\tpools={}\tshapes={shapes}\tlayouts={layouts}\tretained_bytes={live}\tpeak_rust_bytes={peak}",
        pools.len()
    );
}
