# Java follow-up experiments

These instructions cover measurements.zip. Use the main README for the other schedules and current figure numbers.

## Read the follow-up results

| Section | Replay ID | Comparison |
|---|---|---|
| 5.1 | extra | Discovery run on Netty. The final text-object pair differs from native evaluation in all 16 tested processes. |
| 5.1 | checked | Same 44 pairs in the same order after the visibility check. The 17 indexed, 10 equivalent, 3 native and 14 whole-shard requests include zero selective calls. |
| 5.2 | primed | Follow-up moving the fourth request to the front. Compare within this order. |
| 5.2 | DN, DH, DA, DNC | Tags then indentation on Netty, Checkstyle and Spoon. DNC reverses the requests on Netty. |
| 5.2, 5.4 | A1, A2, A11, H1, H2, H11 | Single-repository 14-edit schedules. A means Spoon and H means Checkstyle here. The number gives the focal position. |
| 5.3 | overlap, profile | Eight rotations for combined request times. Six further rotations record candidate selection in nanoseconds in each err file. |
| 5.5 | lexical | H edits 1 and 4 on four repositories. Six rotations. |

O denotes the full native reference. P shares whole-shard passes. TT checks changed paths, TP compares local sets with lookups, and F uses file bitmaps. L compares residual tokens before local subtraction. E tests identical compiled paths and residual tokens. All measurements in the follow-up use original capture scopes. An empty engine cache leaves the operating system's file cache intact. Processes within a block ran concurrently, pinned to different physical cores. Other work sometimes shared the host. Reported intervals describe observed rotations.

The four schedules are frozen.json, diagnostic.json, correct.json and follow.json. The last three were follow-ups to observations during the first study. Diagnostic runs used slices unaffected by the visibility check. The pre-correction run deliberately trips the equality assertion in run.py. The records written before the assertion identify the divergent frame. The diagnostic, corrected and follow-up logs retain their separate outcomes.

In study/new_individual.csv, target_ms is the focal request for the position and two-edit comparisons. It sums the four edit-4 requests in lexical. Its default for other jobs is request 1. Use study/new_sweep.csv for the generated workloads. Only profile records the separate selection timer. In runs/*/requests.tsv the sparse flag identifies selective execution and fallback_parses counts candidate trees for those calls. first_live_mib includes cached inputs and service allocations. Session seconds and RSS come from GNU time. Timings in the text use decimal rounding of medians. A count of zero fallback parses for the native route can accompany native tree construction. The build_parses column records this work.

## Rebuild and replay on Linux

Extract measurements.zip into a fresh directory and enter it. The recorded build used Rust 1.100.1, Tree-sitter 0.25.10, Java 0.23.5 and Linux x86-64. Cargo.lock pins the crate versions. Python 3.10+, taskset, Git and GNU time are required. Cached dependencies may be reused with Cargo's offline option.

~~~sh
cargo build --release --locked --manifest-path engine/Cargo.toml --target-dir build --features phase9-service --bin java-rewrite
python3 -B replay_job.py overlap --exe build/release/java-rewrite --output check-overlap
python3 -B replay_job.py DN --repos /path/to/repos --exe build/release/java-rewrite --output check-DN
~~~

The synthetic workload ships with its inputs. Real replays read blob IDs from the manifest using git cat-file. Supply local clones containing the archived objects under the names netty (netty/netty), spoon (INRIA/spoon), checkstyle (checkstyle/checkstyle), mybatis-3 (mybatis/mybatis-3), guava (google/guava) and commons-collections (apache/commons-collections). Only the repositories used by a job are required. Java project histories and compiled executables are external. Each output path must be new. The helper runs each relevant arm once, serially on one available core, and compares fresh output with the archived oracle. Use the recorded plans for timing rotations. The original launchers assume the research host's directories and core numbers.

For lexical, profile and primed use the instrumented tree instead.

~~~sh
cargo build --release --locked --manifest-path lex/Cargo.toml --target-dir instrumented --features phase9-service --bin java-rewrite
python3 -B replay_job.py profile --exe instrumented/release/java-rewrite --output check-profile
~~~

The compiler tests also require Python packages tree-sitter 0.25.2 and tree-sitter-java 0.23.5. The visibility correction is a compiler postpass. For newly compiled histories run it before invoking the engine. Fresh and guarded retain the two versions of the plans.

~~~sh
python3 -B guard.py fresh rebuilt
diff -qr guarded rebuilt
python3 -B micro.py build/release/java-rewrite
~~~

The micro test compiles both endpoints and checks the exact signed output for an expression containing two operands. The old plan returns no changes. The verified plan and native engine return three additions. The collection manifest, original query snapshots, exclusion ledger and compiled paths are in history.json, fresh.json, screen.json and fresh/. Use the bundled versions for replication. Fetching current histories with collect.py may change the revision lists.
