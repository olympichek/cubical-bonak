# Parallel builds (`--parallel` / `-j`)

On the tower with `GpdLemmas`, a full library check with Agda 2.9.0
took 6 min 42 s with `--parallel` / `-j` and 5 min 34 s sequentially.
The long dependency chain `Prelude → … → GpdLemmas → νGpd` offered
little module-level parallelism. The original comparison cited
[Agda issue #8477](https://github.com/agda/agda/issues/8477).
The cache state was unrecorded. Recheck the dependency graph before
applying this result to a different revision.
