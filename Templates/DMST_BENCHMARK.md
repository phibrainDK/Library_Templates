# DMST benchmarks (Chu-Liu/Edmonds, Tarjan O(m log n))

Library header: `lib/dmst.hpp` (portable transcription of `cf.cpp`, vector-pool
lazy leftist heaps). Driver: `bench_dmst/dmst_new.cpp` (includes the header, so
benches never drift from the library).

Machine: WSL Ubuntu 20.04, g++ 9.4.0, `-O2 -std=c++17`. Times are milliseconds
(best of 3 runs); lower is better. Graphs include a random spanning
arborescence from the root plus random extra edges (weights in `[1, 1e9]`), so
every case is feasible and exercises cycle contraction.

## Throughput: header (`dmst_new`) vs naive O(nm) (`dmst_naive`)

| Case | n | m | cases | new ms | naive ms | speedup |
|---|---:|---:|---:|---:|---:|---:|
| A sparse-small | 200 | 2000 | 5 | 3 | 5 | 1.7x |
| B sparse-med | 500 | 10000 | 5 | 9 | 19 | 2.1x |
| C sparse-large | 2000 | 20000 | 3 | 11 | 85 | 7.7x |
| D dense-large | 2000 | 200000 | 3 | 98 | 1041 | 10.6x |
| E sparse-xlarge | 10000 | 100000 | 3 | 46 | 1312 | 28.5x |

Times vary between runs. The trend is stable: parity on tiny graphs, ~2x at
500 nodes, ~8-11x at 2000 nodes, ~28x at 10000 nodes.

## Correctness (differential vs naive)

| Suite | cases | result |
|---|---:|---|
| `bench_dmst/cases.txt` (n in 2..8, m in 0..56, w in 1..20) | 500 | all match |
| regenerated `gen_small.py 2000 999` (same shape) | 2000 | all match |
| perf A-E above (n up to 10000, w up to 1e9) | 19 | all match |

Total: 2519/2519 outputs identical to the naive O(nm) reference.

## Note on `bench_dmst/dmst_old.cpp` (pointer heaps, do not use)

The old version mixes vertices and edge ids in one `path` stack and finishes
with `state[edge_id] = 2`, writing out of bounds whenever an edge id is `>= n`.
Observed symptoms: `munmap_chunk(): invalid pointer` + abort on `cases.txt`,
and hangs on the perf graphs above. It is kept only as a bug reference. The
header fixes this (vertex-only stack, dead `stem/prev/order` vectors removed)
and additionally skips self-loops and edges into the root when building heaps.

## Reproduce

```bash
cd bench_dmst
g++ -O2 -std=c++17 -o /tmp/dmst_new dmst_new.cpp
g++ -O2 -std=c++17 -o /tmp/dmst_naive dmst_naive.cpp
python3 gen_small.py 500 12345 > /tmp/check.txt
/tmp/dmst_naive < cases.txt > /tmp/a.out
/tmp/dmst_new < cases.txt > /tmp/b.out
diff /tmp/a.out /tmp/b.out
python3 gen_perf.py 7            # writes /tmp/perf_A..E.txt
/tmp/dmst_new < /tmp/perf_E.txt > /dev/null
```

`gen_perf.py` takes a seed argument and always writes the A-E set above.
