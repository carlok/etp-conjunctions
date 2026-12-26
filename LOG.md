# LOG — ETP conjunction census

Running log. Every command that produced a number is listed with its output and timing.
Times are UTC. Machine: Apple M3 Pro (11 cores, 36 GB) unless stated.
`P` is the project root.

## 2026-12-13

### 19:16 Setup
- `git init` in `$P` (local only, no remote).
- `git clone --depth 1 https://github.com/teorth/equational_theories.git vendor/equational_theories`
  → commit `6f6814bdea928079dafad061ee84ca65c7746791` (2026-12-12, "Add collaboration statistics for R-1.15 (#1550)").
- ETP license: Apache License 2.0 (`vendor/equational_theories/LICENSE`).
- `python3 -m venv .venv; .venv/bin/pip install numpy` → Python 3.14.7, numpy 2.5.5.

### ETP implication graph
- `.venv/bin/python -I src/etp_graph.py vendor/equational_theories data/etp_graph.npz` (4.4 s)
  - source: `data/full_entries.json` (12,333 entries; only `proven: true`; finite-only implications excluded),
    plus duality from `data/duals.json` applied to every entry.
  - true implications (incl. reflexive): **8,178,279** (paper/intro.tex: "8178279 (or 37.12%)" of 22,033,636) ✓
  - refuted pairs: 13,855,357; contradictions: 0; unresolved: **0** (without duality: 332 unresolved).
  - 8 entries skipped: they name laws outside 1..4694 (Sheffer, Subgraph order-5+ laws).

### Law compiler
- `.venv/bin/python -I src/laws.py .../All4x4Tables/src/equations.txt build`
  - 4,694 laws, 34 distinct forms (pairs of tree shapes).
  - variables per law: 1:31, 2:779, 3:2090, 4:1447, 5:325, **6:22** (e.g. E4694 `(x◇y)◇z = (w◇u)◇v`).
    The brief's "at most 5 variables / 4^5 assignments" does not hold: up to 4^6 = 4,096 assignments.
  - order: 0:2 (E1,E2), 1:5 (E3–E7), 2:39 (E8–E46), 3:364 (E47–E410), 4:4284 (E411–E4694).
  - computed duals (mirror both sides, renormalise) match `data/duals.json` for all 4,694 laws (84 self-dual).
  - numbering check: E1 `x = x`, E2 `x = y`, E3 `x = x ◇ x`, E43 `x ◇ y = y ◇ x`,
    E4512 `x ◇ (y ◇ z) = (x ◇ y) ◇ z`, E55 `x = x ◇ (y ◇ (y ◇ x))`, E100 `x = x ◇ ((x ◇ x) ◇ y)`. ✓
- `clang++ -std=c++17 -O3 -march=native -Ibuild -o build/cpu_ref src/cpu_ref.cpp` (Apple clang 21.0.0)
- `.venv/bin/python -I tests/test_etp_tables.py vendor/equational_theories build/cpu_ref` (1.2 s)
  - 1,341 tables with `Proves` lists in `All4x4Tables/data/*.txt` (orders 2–197): **0 mismatches**.
    Orders ≤ 4 checked with both the fast core and the independent tree-walking evaluator (`--both`).
  - table convention: `Table[a][b] = a ◇ b` (row a, column b).
  - `refutations4x4.txt` holds 515 order-4 tables (plus 299 order-3 and 10 order-2 in their own files,
    824 in all); the spec's "about 770 representative 4×4 tables" is not exact.

### Local sweeps (CPU reference, `build/cpu_ref`)
- `build/cpu_ref sweep 2 full 0 16 11 data/cpu/n2_full.bin` → 10 distinct vectors, count 16. canon mode: 10 canonical tables (A001329(2) = 10), identical output.
- `build/cpu_ref sweep 3 full 0 19683 11 data/cpu/n3_full.bin` (0.09 s) → **2,639** distinct vectors, count 19,683.
  canon mode (0.04 s): 3,330 canonical tables (A001329(3) = 3330); vectors, counts and representatives identical to full mode.
- n=4 timing samples: canon on lex range [0, 2^24): 2,782,052 canonical tables in 17.9 s (10 threads);
  full on [2^31, 2^31+2^22): 4,194,304 tables in 11.3 s, 29,530 distinct → saved as `data/cpu/n4_full_2147483648_4194304.bin` (GPU test fixture).
- `src/cpu_canon_sweep.sh build/cpu_ref data/cpu/n4c 10` (19:22–19:35 UTC, **12 min 37 s** wall, 10 threads):
  canonical tables (lex-smallest in their S4 orbit; all have lex index < 2^31) weighted by orbit size 24/|Stab|.
  - canonical tables: **178,981,952** = A001329(4) ✓ (sum of `canonical_tables=` over the 128 chunk lines in `logs/cpu_canon_n4.log`)
  - weighted count: **4,294,967,296** = 4^16 ✓
  - distinct law vectors at n = 4: **558,193** → `data/cpu/n4c/n4_canon.bin`
- ETP blueprint (counterexamples.tex) gives "178 985 294" magmas of size at most 4 up to isomorphism, which is
  A001329 summed over n = 0..4 (1+1+10+3330+178981952), i.e. it counts the empty magma; sizes 1..4 give 178,985,293.

### Claim checks (web; subagent read the public Zulip archive, last updated 2026-02-28, and arXiv)
- Zulip thread "Search space for (EqX ∧ EqY) → EqZ" (stream Equational): Le Floch, 2025-09-19 (Prover9) and 2025-09-21
  "59 equivalence classes of conjunctions of laws of order up to 2": classes of *arbitrary* conjunctions of E1–E46
  (23 single laws, 32 pairs, 4 triples), graph given by 129 generating implications. Tao asked 2025-09-22 for data files;
  no conjunction data files exist in the ETP repo (PR #1300 added commentary pages instead). ✓ (live Zulip not opened: needs login)
- Same thread 2025-09-19: incomparable pairs "1, 162, 9472, and 971983 I think" for orders ≤1..≤4; classes 5/23/146/1415.
  Our recount (below) gives 1, 162, 9,472 and **971,963** (20 fewer).
- arXiv:2512.07087 = "The Equational Theories Project: Advancing Collaborative Mathematical Research at Scale" (submitted 2025-12-08). ✓
- arXiv:2609.39872 = Le Floch, "Lattice of 456 semigroup varieties from equations of order up to 4" (2026-09-30); Future work:
  "A much more difficult endeavour would be to determine all conjunctions of magma equations…" (spec paraphrase "task"). Also states
  preliminary work gives "a lower bound of several million equivalence classes" for order ≤ 4 conjunctions, and that order ≤ 3
  ("a few thousand" classes) is "almost determined" in work in progress by other ETP members.
- 55 ∧ 100 ⇒ E3 with "E proves it in 10 steps": no source found (thread, all archived Equational topics, paper, commentary, GitHub search).
  Prover9 (subagent run) proves it with "Length of proof is 10". E run: see Proving section.

### Classes
- `.venv/bin/python -I src/classes.py data/etp_graph.npz data/` → **1,415** classes (largest: 1,496 laws ≡ E2);
  unordered class pairs 1,000,405; comparable 28,442; **incomparable 971,963**.
  order ≤1: 5 classes, 1 incomparable pair; ≤2: 23, 162; ≤3: 146, 9,472; ≤4: 1,415, 971,963.

### Tools
- E 3.5.13 "Countess Grey" (6b40ec873c0b9afdc768c19e0536992554780443) via `brew install eprover`
- Vampire 5.1.0; Prover9/Mace4 2009-11A; Z3 5.1.0 (all /opt/homebrew/bin)

### Extra magmas
- `.venv/bin/python -I src/extra_magmas.py vendor/equational_theories build/cpu_ref data/extra_magmas.tsv` (0.6 s):
  564 distinct tables of order 5–197 (All4x4Tables/data/*.txt incl. plan.txt, interesting_finite_magmas/order5_magmas.txt,
  smallest_magma_examples.txt).

### Runpod (REST API v2, https://api.runpod.io/v2; v1 and GraphQL are deprecated per docs.runpod.io)
- 19:31 UTC `runpod_ctl.py price`: RTX 4090 community $0.34/h, availability LOW→NONE for community; secure $0.89/h. No pods, no network volumes.
- 19:31 first create → HTTP 400 "no longer any instances available". Retried every 2 min (`pod/create_retry.sh`, same authorized spec).
- **19:36:27 UTC pod `ruqwoerijlor2j` created**: community RTX 4090, $0.34/h, 32 vCPU, 125 GB RAM, host CUDA 12.8, image
  `nvidia/cuda:12.4.1-devel-ubuntu22.04`, 30 GB container disk, no volume, ports 22/tcp; restarts NEVER + terminateOnExit;
  in-pod deadline loop 3 h; stopAt 2026-12-14T01:36:26Z; local watchdog (`pod/watchdog.sh`) deadline 22:46:27 UTC.

### GPU sweep on the pod (all times UTC)
- 19:38 SSH up (apt install of openssh-server took ~2 min). `pod/pod_setup_and_test.sh`:
  nvcc 12.4.131 (`-O3 -arch=sm_89`), g++ 11.4.0, driver 570.133.20, Ubuntu 22.04.4. `sweep_gpu` kernel: 168 registers, 0 spills.
  Tests (GPU output merged with `cpu_ref merge`, sha256 compared with the local CPU file):
  n=2 PASS, n=3 PASS, n=4 range [2^31, 2^31+2^22) PASS, n=4 same range with 2^15-slot table and 2^20 chunks (2 host spills) PASS.
- 19:40 **benchmark** `pod/pod_bench.sh`: 10^8 tables (16 blocks of 6.25M spread over the index space):
  kernel 2.50 s → **4.0·10^7 tables/s → full n=4 extrapolates to 0.030 GPU-hours** (gate: 8 GPU-h, $10). Gate passes.
- 19:41–19:45 **full sweep** `pod/pod_full.sh` (4 min 8 s wall incl. merge; kernel 98 s over 16 segments of 2^28):
  n=4 distinct vectors **558,193**, counted 4,294,967,296 = 4^16 ✓; n=3 2,639 (19,683 ✓); n=2 10 (16 ✓).
  sha256 (uncompressed): n2 06181f5c…, n3 e4d31826…, n4 cf278ab6… (`data/gpu/SHA256SUMS`).
- **Cross-check**: sha256 of the record section (bytes after the 28-byte header) of GPU `n4_full.bin` (full labelled
  enumeration, no canonicalisation) = CPU `n4_canon.bin` (canonical forms × orbit size, Mac) =
  `f1ae1e13a1f1387cf0c92f320ff0a6bfadf0a32c7e652344a70222ea72b537ef`: same vectors, counts and lex-smallest representatives.
  GPU n2/n3 files byte-identical to the CPU files.
- zstd -19 on the pod: n4 337,148,600 → 6,147,753 bytes. Copied to `data/gpu/`; `shasum -a 256 -c` OK for the .zst files and
  the decompressed files.
- **19:47:45 pod terminated** (`DELETE /v2/pods/ruqwoerijlor2j` → 204; GET → 404 "pod not found").
  `GET /v2/network-volumes` → []. One unrelated pod of the same account was running; it is not part of this work's cost.
- Pod runtime 19:36:27–19:47:45 = 678 s → 678/3600 × $0.34 = **$0.064** GPU; 30 GB container disk ≈ $0.0008.
  Billing API had no record yet.

### Census (local, Mac)
- `build/census data/census_meta.txt data/census/rows_summary.txt data/census/pairs_emergent.tsv --vec data/gpu/n2_full.bin
  --vec data/gpu/n3_full.bin --vec data/gpu/n4_full.bin --hex build/extra_vectors.hex --frontier=data/census/base_facts.tsv`
  (15 s): **558,767 distinct rows** (n=2,3,4 vectors and the 564 extra magmas of order ≥5, deduplicated across inputs),
  0 class inconsistencies, 0 closure violations. **971,963 incomparable class pairs**, 947,131 with at least one emergent
  guess, **325,082 collapse guesses** (A ∧ B ⊨ E2 on all data), 622,049 non-collapse.
- Validation: pair 55 ∧ 100 has support 1 row, 668 emergent classes, strongest = E4; E3 ∈ Em ✓ (gate passes).
  E 3.5.13 (`src/prove.py tptp 55 100 4` / `... 3`, `eprover --auto --proof-object`) proves 55 ∧ 100 ⊨ E4 and ⊨ E3;
  Vampire 5.1.0 proves ⊨ E4. Since E4 ⊨ E55 and E4 ⊨ E100 in ETP's graph, 55 ∧ 100 is equivalent to E4.
- Order ≤2 validation on full data: `.venv/bin/python -I src/validate_order2.py work/lefloch_59_zulip_extract.txt
  data/census/order2_validation.json data/gpu/n2_full.bin data/gpu/n3_full.bin data/gpu/n4_full.bin --hex build/extra_vectors.hex`
  → 59 closed sets = Le Floch's 59 exactly, all 129 of his generating implications hold, 0 disagreements with ETP's graph. ✓
- Reduction of the proving targets. A first version ("frontier": every fact (A,B,C) with no one-step weakening along a
  Hasse cover A ⇒ A′ that still guesses C, over all guessed C) gave 79,928,987 facts (597,567,013 facts in P) — unusable;
  removed. Replaced by a **descent** from each pair's strongest guesses: follow one-step weakenings that keep C guessed
  until none applies; a proof of the end point proves every fact above it. 4,407,711 strongest facts → 4,725,882 weakening
  steps → **1,825,912 base facts** (`data/census/base_facts.tsv`: repA repB repC support flags covered), of which
  **45,219 collapse** (C = E2) and 1,780,693 non-collapse. flags (bit0/bit1: C is *not* refuted by our finite data for A
  alone / B alone, although ETP refutes it): 0 → 1,821,643; 1 → 2,793; 2 → 1,476.

### Proving pilot (local, 11 cores)
- 220 random collapse + 220 random non-collapse base facts (seed 20261213), `src/prove.py run e 2 11 ...` (E 3.5.13, 2 s):
  collapse 171 Theorem / 7 CounterSatisfiable / 42 Unknown (19 s wall); non-collapse 105 Theorem / 23 CounterSatisfiable /
  92 Unknown (41 s wall). Extrapolated: all non-collapse base facts at 2 s ≈ 92 h; collapse ≈ 65 min.
- Mace4 2009-11A on the 134 pilot facts E left Unknown: `src/prove.py run mace4 5 4 work/pilot_unk.tsv work/pilot_unk_m5.jsonl`
  (`mace4 -n 5 -N 8 -t 5`, 216 s): **52 CounterModel / 82 Unknown**. `src/verify_models.py` (tree-walking evaluator
  `cpu_ref eval --generic`): 52/52 verified (A and B hold, C fails); sizes 5:35, 6:13, 7:2, 8:2; 51 distinct vectors.
  (A first attempt hung on `mace4 --version`, which reads stdin; that probe was killed. No result lost.)

### Structured families of order 5–8 (Carlo asked whether the GPU could do more)
- `src/family_sweep.cpp` (new): every law evaluated exhaustively on x◇y = x + f(y−x) (ti), f(x)+g(y) (fg), ax+by+c (affine)
  mod N. `tests/test_family.sh`: vectors equal `cpu_ref eval --generic` on ti 5, ti 6, affine 7, affine 8, fg 4 — PASS.
- `build/family_sweep FAM N 6 work/fam/FAMN` (`logs/family_sweep.log`, Mac, 6 threads, shared with E):
  ti5 3,125 → 738 distinct (0.15 s); ti6 46,656 → 11,000 (0.8 s); ti7 823,543 → 21,715 (11 s); ti8 16,777,216 → 107,075
  (223 s); affine5..8 → 19/…/50/58; fg5 9,765,625 → 1,898 (142 s).
- `src/recensus.sh work/census_fam <all family hex>`: rows 647,646; 0 inconsistencies (closure check passes on all
  family vectors). Σ|Em| over non-collapse pairs 171,190,434 → 169,305,813 (**−1.1%**); collapse pairs 325,082 → 324,191.
  Adding the 51 pilot countermodels as well (`work/census_ti`, without fg5): 169,132,628, i.e. ≈173k emergent facts removed
  by 51 targeted vectors (≈3,400 each) against ≈21 per family vector.
- Brute force is out of reach beyond n = 4: 5^25 ≈ 2.98·10^17 tables, ≈ 2.4·10^2 years at the pod's 4.0·10^7 tables/s.
  Conclusion: more GPU time on enumeration would have cost cents and moved little; targeted model search (CPU) is the lever.
- The Le Floch Zulip extract (third-party text, used only as validation input) now lives in `work/`, outside the release.

### Prover pod (approved budget about $3; one community RTX 4090 pod used for its CPUs)
- 20:27 `runpod_ctl.py price`: community $0.34/h, availability NONE; no pods, no volumes.
- Pod body: same safety net as before (`pod/make_pod_body.py`, now with a name and an optional vCPU floor),
  name "batch-job", in-pod deadline 9.5 h, stopAt +10 h, local watchdog deadline 06:14:37 UTC → cost cap ≈ $3.40.
- 20:29:37 pod `3mv1inj5gty5fr` created after one retry, but with **8 vCPUs** (the first pod had 32). Too few to beat
  the Mac; **terminated 20:30:14** (204, then 404) after 37 s ≈ $0.0035. Pods [] and network volumes [] after.
- The v2 create body takes `gpu.minVcpuCountPerGpu` (placement filter). `MIN_VCPU=v runpod_ctl.py price`:
  availability LOW for v = 16 and 24, NONE for 32. Retrying with `MIN_VCPU=24` (`pod/create_retry.sh ... 60 9.5 10 batch-job`).
- **20:30:43 pod `mvkrjt0gnvthcz` created** (`MIN_VCPU=24`): community RTX 4090, $0.34/h, 28 vCPU (cgroup quota
  cpu.max 2380000/100000 ≈ 23.8 CPUs), 100 GB RAM, same image and safety net; stopAt 2026-12-14T06:30:42Z, in-pod
  deadline 9.5 h, local watchdog (`pod/watchdog.sh`, `logs/watchdog2.log`) deadline 06:15:43 UTC.
- The host has no public IP: `ssh.direct` stays null, so SSH/scp are unavailable. Files move through the exec endpoint
  instead (`src/pod_xfer.py`: base64 chunks, sha256 checked at both ends). Upload: job 391,642 bytes
  (sha256 87567a30…), Mace4 seed 27,380 bytes (48e5d610…), both verified on the pod.

### Local prover runs up to the hand-over (Mac, E 3.5.13 / Mace4 2009-11A; E run stopped at 20:37 to move to the pod)
- `src/prove.py run e 2 11 data/prove/base_collapse.tsv work/collapse_e2.jsonl`: 24,315 of 45,219 collapse base facts done
  in 2,462 s: **18,922 Theorem, 568 CounterSatisfiable, 4,825 Unknown**.
- Sample (`data/prove/sample_noncollapse.tsv`, 1,000 = 4 support buckets × 250, seed 20261213), E 2 s with 3 jobs (666 s):
  543 Theorem, 87 CounterSatisfiable, 370 Unknown. By bucket (Theorem/CSat/Unknown): support 1: 159/10/81;
  2–9: 98/33/119; 10–99: 118/21/111; ≥100: 168/23/59.
- `src/refute_loop.py work/sample_unk.tsv work/sample_mace.jsonl 5 3 200 --models work/pilot_unk_m5.jsonl` (470 s):
  188 Mace4 models + 28 propagated = **216 of 370 refuted**, 154 Unknown; `verify_models.py`: 216/216 verified,
  sizes 5:133, 6:49, 7:18, 8:16.
- These records seed the pod run (proof text stripped in the seed; the full local files are kept in `work/`).
- Pod setup (`pod/prover_setup.sh`, three attempts):
  1. Ubuntu 22.04 has no `prover9` package → LADR 2009-11A built from source
     (www.cs.unm.edu/~mccune/prover9/download/LADR-2009-11A.tar.gz, sha256 c32bed58… = Homebrew's, OK).
     mace4 builds; prover9's link fails (missing -lm) and is not used.
  2. E's site now serves E 3.5.16 under V_3.5/E.tgz (sha256 d0d0e367…, dated 2026-12-12; Homebrew's 918f8c5e… no longer
     matches). To keep the Mac's version, E is built from github.com/eprover/eprover tag **E-3.5.13 = commit
     6b40ec873c0b9afdc768c19e0536992554780443** (the commit the Mac binary reports; archive sha256 a4b51da4…).
     The pod binary prints "E 3.5.13 Countess Grey (unknown)" (no .git in an archive).
  3. Vampire 5.1.0 official `vampire-Linux-X64.zip` (sha256 495828dc… from the GitHub release metadata, OK):
     "Vampire 5.1.0 (Release build, commit 7b2f410 on 2026-08-13)".
  Pod: Intel Xeon Platinum 8352V, Python 3.10.12, numpy 1.21.5, g++ 11.4.0, Ubuntu 22.04.4.
  Smoke tests: E and Vampire prove 55 ∧ 100 ⊨ E4; `cpu_ref eval --generic` on a 2-element table gives the same vector
  as on the Mac (sha256 fa760bfe…).
- 20:45:24 `JOBS=24 pod/prover_run.sh` started (pass A: E --auto 2 s on the facts not yet done; 25,315 seeded records).
- 20:51:22 pass A done (`done 20904 in 357s`, about 60 facts/s at 24 jobs vs about 10/s on the shared Mac). Merged
  (`res/s1.summary.txt`): 46,219 facts → **35,757 proved, 1,345 refuted, 9,117 open**; collapse 35,214 / 1,042 / 8,963.
  E's 2 s outcomes are bimodal (pod: Theorem median 0.004 s, p90 0.007 s; Unknown median 2.02 s), so most remaining facts
  will use the whole 60 s. Snapshot fetched (`pod/fetch_results.sh`, 5,841,872 bytes, sha256 35d9e0a1…).
- 20:5x updated `src/prove.py` on the pod (sha256 6358d6cc…): per-record flush, `stop_epoch.txt` = 1797225900
  (2026-12-14T05:25:00Z, no new problem starts after it) and `shuffle_seed.txt` = 20261213 (random order, so a pass cut
  by the stop time covers a random subset). Plan: E 60 s on all open facts, Vampire 60 s on as many survivors as time allows.
- 21:05:17 pass B done (`refute_loop.py ... 5 24 1000`): 257 Mace4 models + 518 propagated, 8,188 Unknown, 0 rejected.
  Merged (`res/s2.summary.txt`): **35,757 proved, 2,120 refuted, 8,342 open**; collapse 35,214 / 1,817 / 8,188.
  Pass C (E --auto-schedule 60 s, 8,342 facts, shuffled) started. Snapshot 8,905,142 bytes (sha256 9e2056be…).
- `src/verify_models.py --hex-out work/models_r1.hex work/pod_res/job/res/raw_mace5.jsonl work/pilot_unk_m5.jsonl`:
  1,043 countermodels (incl. propagated records), **1,043 verified**, sizes 5:685, 6:94, 7:212, 8:52; 438 distinct vectors.
- Refined census `src/recensus.sh work/census_r1 <9 family hex> work/models_r1.hex` (rows 648,035; 0 inconsistencies;
  the 438 model vectors add 389 new rows): collapse pairs 325,082 → **323,834**; non-collapse Σ|Em| 171,190,434 → 168,794,158;
  base facts 1,790,995 (44,765 collapse).
- **Coverage of the collapse guesses** (sum of `covered` over base facts by status, `res/s2.status.tsv`): of 325,082
  collapse guesses (r0), **285,576 descend to a proved base fact and are therefore proved** (A ∧ B ⊨ x = y);
  27,229 descend to an open base fact; 12,277 to a refuted one (a refuted base fact says nothing about the pairs above it).
- Consistency: all 35,214 proved collapse base pairs still collapse in the refined census (0 contradicted by any model);
  the 543 proved sample facts hold in all 143,058 new rows (families + countermodels): 0 contradicted.
- Yield check on the hard remainder: pass C (E --auto-schedule 60 s, shuffled) finished **196** facts by 21:14
  (first 73: 72 Unknown, 1 CounterSatisfiable, 0 Theorem). Vampire 5.1.0 `--mode casc -t 60s` on 20 random open collapse
  facts (Mac, `work/vamp_probe.jsonl`, 5 jobs, 240 s): **0 of 20** proved. At this yield the full 60 s passes on all ~8,300
  open facts (~8 h of pod time, ~$2.7) would resolve at most a few percent, so the run was cut back to a measured design
  (spending less than approved; the rest was offered as an option):
  `pod/prover_run2.sh`: C1 both provers 60 s on the 154 open sample facts; C2 both provers 60 s on one random 1,000 of
  the 8,188 open collapse facts (seed 20261213); C3 both provers 600 s on 12 sample + 12 collapse survivors.
  21:14:04 pass C stopped (driver killed first, then the E processes); stage 2 started.
- `src/census.cpp`: optional env `CENSUS_DESCENT_MAP=PATH` writes `repA repB repC baseA baseB` for every strongest fact
  (base_facts.tsv unchanged: sha256 c407cb1d… before and after). `CENSUS_DESCENT_MAP=data/census/descent_map.tsv
  src/recensus.sh work/census_r0_map`: 4,407,711 lines (= strongest facts).
- `src/strongest_status.py data/census/descent_map.tsv work/pod_res/job/res/s2.status.tsv work/strongest_s2.tsv`
  (status after pass B): collapse 325,082 strongest = 285,576 proved via their base fact, 12,277 base-refuted,
  27,229 base-open. Non-collapse 4,082,629 strongest = 2,547 proved via base, 814 base-refuted, 275 base-open,
  4,078,993 untried (only the 1,000-fact sample was attacked).
- Local (Mac, free): `src/prove.py run e 2 8 data/prove/order3_strongest.tsv work/order3_e2.jsonl` on every strongest guess
  with both laws of order ≤ 3 not yet proved via its base fact: 51,468 facts (order ≤ 2: 436 non-collapse + 7 collapse;
  order 3: 50,819 + 206). Started 21:2x UTC, log `logs/prove_order3_e2.log`.
- 22:1x `prove.py run e 2 8 data/prove/order3_strongest.tsv work/order3_e2.jsonl`: `done 51468 in 2609s` (laptop, 8 jobs).
- `src/family_refute.py data/prove/order3_strongest.tsv work/order3_family.jsonl <9 family tsv, order 5 first>`:
  2,735 facts refuted by a family table (356 s); `verify_models.py work/order3_family.jsonl`: 2,735 verified, 0 failed
  (sizes 5:749, 6:854, 7:483, 8:649).
- `summarize.py data/prove/order3_strongest.tsv work/o3s1 work/order3_e2.jsonl work/order3_family.jsonl`: 51,468 →
  **43,883 proved (E 2 s), 4,095 refuted (2,735 family model, 1,360 E saturation), 3,490 open**; no contradiction.
- `refute_loop.py work/o3s1.open.tsv work/order3_mace5.jsonl 5 8 500 --models work/pilot_unk_m5.jsonl
  work/pod_res/job/res/raw_mace5.jsonl work/order3_family.jsonl` started (log `logs/refute_order3.log`).
- `refute_loop.py` on the 3,490 open order-≤3 facts finished in 113 s: 386 Mace4 models + 430 propagated, 0 rejected,
  2,674 Unknown. The Unknowns were fast (median 0.022 s): a hand run (`mace4 -n 5 -N 8 -t 5` on 3 ∧ 63 ⊨ 1489) ends
  `exit (exhausted)`, i.e. Mace4 searched sizes 5–8 completely and no model exists there. `src/prove.py` now records
  Mace4's exit reason in `exit` (summarize.py shows it in the open list). Rerun to get it:
  `prove.py run mace4 5 8 work/o3_m4unk.tsv work/order3_mace5x.jsonl` (95 s): **2,635 exhausted, 39 max_sec_no**.
  With orders 2–4 covered by the census, the 2,635 have **no countermodel of size ≤ 8**. (Still not evidence of truth
  beyond that; infinite or larger countermodels may exist.)
- Yield probe: `prove.py run esched 60 8 work/o3_probe48.tsv work/o3_probe48_e60.jsonl` on 48 random exhausted facts.
- Probe result: E --auto-schedule 60 s proved **0 of 48** exhausted order-≤3 facts (all Unknown), so no pod time is
  spent on them. Pod clock check: C2 E 60 s finished at about 22:06 UTC (`done 934 in 2299s`; 66 of the 1,000 were
  already done in pass C): 7 Theorem, 39 CounterSatisfiable, 954 Unknown. Vampire 60 s on C2 running.
  (Times in this log are UTC; Mac-side `date` output is CET = UTC+1.)
- Local: `prove.py run mace4 5 8 work/s2_open3.tsv work/open_mace5x.jsonl` on the 8,342 facts open after pass B, to record
  Mace4's exit reason (log `logs/open_mace5x.log`).
- 22:48:14 C2 done (Vampire `done 1000 in 2506s`); c12 (the 1,154 stage-2 facts): 10 proved, 58 refuted, 1,086 open.
  C3: E 600 s `done 24 in 605s`, Vampire 600 s `done 24 in 600s`. 23:08:21 `== stage 2 done`; s4: open 8,272.
- 23:10 final snapshot `pod/fetch_results.sh mvkrjt0gnvthcz work/pod_res` (15,051,278 bytes, sha256 4fdaeb9e…, 36 files);
  sha256 of the 12 result files (raw_*.jsonl, s4.*, c12.summary.txt) computed on the pod and locally: all equal
  (`work/pod_final_sums.txt`). Pod manifest at `work/pod_res/job/pod_manifest.txt`.
- **23:11:00Z `runpod_ctl.py terminate mvkrjt0gnvthcz` → HTTP 204; `get` → HTTP 404 "pod not found"; `list` → pods [],
  network-volumes [].** Watchdog: `2026-12-13T23:11:06Z pod gone, watchdog exits`.
- **Cost.**
  | pod | what | life | cost |
  |---|---|---|---|
  | ruqwoerijlor2j | GPU sweep (RTX 4090) | 678 s | $0.0648 (billing API: GPU 0.06409 + disk 0.00069) |
  | 3mv1inj5gty5fr | prover pod, 8 vCPU, terminated at once | 37 s | $0.0034 (billing API) |
  | mvkrjt0gnvthcz | prover pod, 28 vCPU | 20:30:43–23:11:00, 9,617 s | ≈ $0.92: 9,617 s × $0.34/h = $0.908 + disk |
  **Total ≈ $0.99** (GPU cap $10, proving cap $5; the ~$3 approved for the prover pod was not used up, because the
  measured 60 s yield on the hard remainder was ~1–5 %).

## Final merge (2026-12-13, after the pod was gone)
- `prove.py run mace4 5 8 work/s2_open3.tsv work/open_mace5x.jsonl` (laptop, 8 jobs) on the 8,342 facts open after pass B:
  collapse 5,636 exhausted / 2,549 max_sec_no / 3 CounterModel; non-collapse 86 exhausted / 68 max_sec_no.
- `bash src/final_summaries.sh data/prove` (merges the 19 result files listed in the script; Mac records first):
  - `verify_models.py`: **4,813 countermodels, 4,813 verified, 0 failed** (sizes 5:2071, 6:1219, 7:726, 8:797);
    813 distinct vectors → `data/prove/countermodel_vectors.hex`.
  - **collapse base facts** (45,219): **35,222 proved** (E 2 s 35,214; E 60 s 8), **1,879 refuted** (saturation: E 2 s 1,042, E 60 s 40, Vampire 60 s 19;
    model 778), **8,118 open** (Mace4 exhausted 5,585, i.e. no model of size 2–8 at all; time limit 2,533).
  - **non-collapse sample** (1,000): **546 proved** (E 2 s 543, E 60 s 2, Vampire 60 s 1), **303 refuted** (E saturation 87,
    model 216), **151 open** (exhausted 84, time limit 67). By support bucket, proved/refuted/open:
    1: 159/22/69; 2–9: 98/105/47; 10–99: 120/104/26; ≥100: 169/72/9.
  - **order ≤ 3 strongest guesses** (51,468): **43,883 proved** (E 2 s), **4,911 refuted** (model 3,551, E saturation
    1,360), **2,674 open** (exhausted 2,635, time limit 39).
  - no contradiction anywhere (summarize.py exits 1 on proof + countermodel or proof + saturation; strongest_status.py
    exits 1 on a refuted fact whose base fact is proved).
  - **strongest guesses** (`strongest_status.py`, 4,407,711): collapse 325,082 → **285,948 proved** (88.0 %), 1,890
    refuted, 8,122 open, 10,580 base-refuted, 18,542 base-open; non-collapse 4,082,629 → **56,535 proved**, 5,200 refuted,
    2,813 open, 1,361 base-refuted, 262 base-open, 4,016,458 untried.
    By largest law order of the pair: maxorder ≤ 2: 508 strongest guesses, **496 proved, 12 refuted, 0 open**;
    maxorder 3: collapse 3,439 (3,415 / 12 / 12 open), non-collapse 50,849 (43,300 / 4,887 / 2,662 open).
  - proof objects: all 79,651 proved records (35,222 + 546 + 43,883) carry a refutation proof (E CNFRefutation /
    Vampire refutation).
- Refined census `src/recensus.sh work/census_final <9 family hex> data/prove/countermodel_vectors.hex`: rows 648,199
  (813 model vectors → 553 new rows; 0 inconsistencies), pairs with guesses 944,400, **collapse pairs 323,833**,
  non-collapse Σ|Em| 168,485,445 (r0 171,190,434), base facts 1,780,884 (44,764 collapse). 55 ∧ 100: unchanged
  (support 1, |Em| 668, strongest = {E4}; E4 ⇒ E3). Copied to `data/census_refined/`.
- `bash src/make_manifest.sh logs/pod/pod_manifest.txt work/pod_res/job/pod_manifest.txt` → `data/prove/MANIFEST.txt`.
- `bash src/make_release.sh` (6 min 21 s): `release/`, 48 files, 60 MB; `cd release && shasum -a 256 -c SHA256SUMS`: all OK.
- Correction: `summarize.py` labelled every CounterSatisfiable "e-saturation" whatever the prover; now
  `<prover>-saturation`. Rerun `bash src/final_summaries.sh data/prove`: same totals; collapse refutations by saturation
  split as E 2 s 1,042, E 60 s 40, Vampire 60 s 19. Vampire 60 s on the 1,000 collapse subset: 6 Theorem (all also
  proved by E 60 s), 19 CounterSatisfiable, 975 Unknown. All 600 s runs (E and Vampire, 24 facts): Unknown.
  The earlier estimate "~8 h of pod time" for the full 60 s passes should read 8,342 × 60 s ÷ 24 ≈ 5.8 h per prover.
- Distinct facts over the three sets (`cat data/prove/{collapse,sample,order3}.status.tsv | awk …`): 97,676 facts,
  **79,651 proved, 7,090 refuted, 10,935 open**.
- Tests, all PASS (2026-12-14 00:0x UTC): `build/test_core` (`test_core OK`); `tests/test_etp_tables.py vendor/equational_theories
  build/cpu_ref` (1,341 tables, 0 mismatches); `tests/test_family.sh` (ti5, ti6, affine7, affine8, fg4);
  `tests/test_status.py` (summarize and strongest_status on hand-made cases, incl. contradiction exits).
- Zulip draft (not posted): `drafts/zulip.md`. Write-up: `WRITEUP.md`. Release: `release/` (README filled in).
- Release rebuilt after the saturation relabel (`bash src/make_release.sh`), SHA256SUMS refreshed after the README edits:
  48 files, 60 MB, `shasum -a 256 -c SHA256SUMS` all OK.
- Key hygiene: `grep -rlF -f <key file>` over the project folder and scratch space: 0 files contain the key.
- 2026-12-14: the remaining 60 s passes (about 10 pod-hours, ≈ $3.4) on the ~7,200 open collapse facts
  not yet tried at 60 s. No further pod. The open lists stay as released.

## 2026-12-14: size-13 countermodels reported by another session
- Another Claude session ran `mace4 -n 2 -N 14 -t 90` on the 8 open collapse base facts of order ≤ 3.
  Its inputs and outputs were copied to `work/peer_mace14/` (and `release/extra/peer_mace14/`). Its `.in` files match
  `src/prove.py p9 A B 2` up to outer parentheses.
- Exits: 65∧264 and 75∧261 `max_models` (a model of size 13 each, both idempotent); 73∧124 and 206∧274 `exhausted`
  (no nontrivial model of size 2–14); 75∧167, 75∧209, 117∧264, 167∧264 `max_sec_no`.
- The models were extracted to `work/peer_mace14.jsonl`; `verify_models.py`: 2 verified, 0 failed (size 13).
- Propagation over all open facts of the three sets → `work/peer_mace14_prop.jsonl`: **298 open collapse facts refuted**
  (incl. 75∧209 and 117∧264), `verify_models.py`: 298 verified. 266 of the 298 had Mace4 `exhausted` at sizes 5–8.
  The two models contradict none of the 79,651 proved facts.
- `src/final_summaries.sh` now also reads `work/peer_mace14*.jsonl`. Rerun `bash src/final_summaries.sh data/prove`:
  5,113 countermodels, 5,113 verified (13: 300), 815 distinct vectors;
  collapse 45,219 → 35,222 proved / **2,177 refuted** (model 1,076) / **7,820 open** (exhausted 5,319, time limit 2,501);
  sample unchanged; order3 51,468 → 43,883 / **4,915** / **2,670** (exhausted 2,631, time limit 39);
  strongest collapse: proved 285,948, refuted 2,188, open 7,824, base-refuted 10,941, base-open 18,181;
  maxorder 3 collapse 3,415 / 16 / 8 open. Distinct facts 97,676: 79,651 proved, 7,388 refuted, 10,637 open.
- All 143,435 family + countermodel rows against all 79,651 proved facts: 0 contradicted.
- Refined census rerun (`src/recensus.sh work/census_final <9 family hex> data/prove/countermodel_vectors.hex`): rows 648,201,
  815 model vectors → 555 new rows, 0 inconsistencies, 0 closure violations; **collapse pairs 323,513**; base facts 1,786,360;
  non-collapse Σ|Em| 168,466,669. Copied to `data/census_refined/`.
- WRITEUP.md, release/README.md and drafts/zulip.md updated with these numbers; the write-up now says that Mace4 stopping at
  size 8 overstated the "no small model" lists.
- `bash src/make_release.sh` rerun (now also copies `work/peer_mace14/` to `release/extra/peer_mace14/`); README row added;
  SHA256SUMS refreshed: 64 files, 59 MB, `shasum -a 256 -c SHA256SUMS` all OK.

## 2026-12-14: stage 3 (local sweep of bigger families and Mace4 9–16, then a pod on survivors)
- `src/affine_sweep.py` (new): law vectors of x◇y = a·x + b·y + c over Z_n or GF(q), computed symbolically (linear forms).
  Check: Z_n for n = 5..8 gives exactly the distinct vectors of the brute-force `family_sweep` affine5..8 (0 differences);
  GF(4), GF(8): 30 tables, vectors equal `cpu_ref eval --generic` (0 mismatches). Runs: `affine_sweep.py <eq> 9 64
  work/fam/affine9_64` (log `logs/affine_sweep.log`), `affine_sweep.py <eq> gf 4,8,9,16,25,27,32,49,64 work/fam/gfaffine`.
- `src/check_facts.py` (new): brute-force check of CounterModel records on the three laws only (independent of cpu_ref and
  of the sweep). Agrees on the 298 size-13 records and the 2,735 order-3 family records; rejects a planted bad record.
- `src/prove.py`: env `MACE4_SIZES=LO-HI` (records labelled `mace4-LO-HI`); test: 65∧264 → size-13 model in 6 s,
  73∧124 → exhausted 9–16 in 0.07 s.
- 08:1x `runpod_ctl.py price` (MIN_VCPU=24): community $0.34/h, availability LOW. Pods [], volumes [].
- **08:12:54Z pod `w5opo9pp2w3z9m` created** ("prover-3", community RTX 4090, $0.34/h, container disk 30 GB, stopAt
  18:42:52Z, in-pod deadline 10 h). Local watchdog terminates at 18:27:54Z (`logs/watchdog3.log`). Worst case ≈ $3.6,
  inside the $4.07 left of the $5 proving cap.
- Pod setup (`pod/prover_setup.sh`): same pinned E 3.5.13 (commit 6b40ec8), Vampire 5.1.0 (7b2f410), Mace4 2009-11A;
  cgroup quota 25.5 CPUs. Job bundle sha256 773c190c…; `facts/stage3.tsv` = all 10,637 open facts (sha256 4ca8e6d8…),
  started before the family filter so the pod is not idle; stop_epoch 1797270000 (17:40Z).
- 08:14:34Z pod: `JOBS=24 bash pod/prover_run3.sh` (S3a E `--auto-schedule` 60 s on all, then S3b Vampire 60 s on E's leftovers).
- Local, same time: `MACE4_SIZES=9-16 refute_loop.py work/open_m916.tsv work/mace916.jsonl 20 8 200`
  (collapse facts first, then sample, then order 3; log `logs/mace916.log`).
- 08:19Z `pod/auto_finish.sh w5opo9pp2w3z9m <17:55Z>` started (log `logs/auto_finish.log`): result copies every
  20 min, then final fetch + sha256 + terminate.
- Z_n affine sweep 9..64 finished: n=64 params=262144 new_vectors=14 total=5489

## 2026-12-15: stage 3 folded in
- The Mac slept after auto_finish's fetch at 2026-12-14T16:43:37Z, so auto_finish never logged "done". The pod deleted
  itself on its own deadline. `src/runpod_ctl.py list` (2026-12-15 07:24Z): pods HTTP 200 [], network-volumes HTTP 200 [].
  **Stage 3 cost $3.44** (account balance before and after).
- Pod results kept: `work/pod3_res/raw3_e60.jsonl` is complete (10,637 records: 43 Theorem, 250 CounterSatisfiable).
  `raw3_v60.jsonl` is partial (1,777 records: 18 CounterSatisfiable). `work/mace916.jsonl` is complete (10,637; 1,559 CounterModel).
- `src/family_refute.py work/open_all.tsv work/fam3.jsonl work/fam/affine9_64.tsv work/fam/gfaffine.tsv`: facts 10,637,
  family rows 5,930, refuted 2,971. `src/check_facts.py <equations.txt> work/fam3.jsonl`: 2,971 ok, 0 failed.
- `src/final_summaries.sh` now also reads `work/fam3.jsonl work/mace916.jsonl work/pod3_res/raw3_e60.jsonl work/pod3_res/raw3_v60.jsonl`.
  `bash src/final_summaries.sh data/prove` (log `work/final_stage3.log`): countermodels 9,643, verified 9,643, sizes 5–61;
  1,171 distinct vectors. Collapse 45,219 → 35,265 / 5,190 / 4,764 open. Sample 546 / 324 / 130. Order3 43,883 / 5,155 / 2,430.
  Strongest collapse: proved 286,439, refuted 5,203, open 4,766. maxorder 3 collapse 3,415 / 20 / 4 open;
  non-collapse 43,300 / 5,123 / 2,426. Distinct facts in the three sets: 97,676 = 79,694 proved, 10,660 refuted, 7,322 open.
- Proof/refutation overlap over all 25 result files: 79,795 proof records, 10,732 refutation records, 0 shared facts.
  The row-level check (every family/countermodel row against every proved fact) was NOT rerun for the stage 3 rows.
- Open facts with Mace4 `exhausted` at sizes 9–16: collapse 58, sample 5, order3 469.
- Leads: E73 ∧ E124 and E206 ∧ E274 (collapse guesses, both laws of order 3). Mace4 exhausted 2–14 (peer run) and 9–16.
  E 60 s GaveUp (pod). Vampire 5.1.0 `--mode casc -t 60` (local, `work/leads/`): Timeout on both.
- Refined census: `sh src/recensus.sh work/census_stage3 work/fam/*.hex data/prove/countermodel_vectors.hex`: rows 649,253,
  collapse pairs 319,140, base facts 1,830,613. Previous `data/census_refined/` moved to `work/census_refined_prev_2026-12-14/`.
  The census's stderr (inconsistency counts) was not captured this time.
- `src/make_release.sh` now also copies affine9_64 and gfaffine. Rerun: 66 files, 60 MB. The README table and checks were
  updated, SHA256SUMS refreshed, and `shasum -a 256 -c` is all OK. WRITEUP.md and drafts/zulip.md were updated to the stage 3 numbers.

## 2026-12-15: row-level check, and stage 4 (Vampire 60 s on the rest; cost cap $2.50)
- New `src/check_rows_vs_proved.py`: `src/check_rows_vs_proved.py src/final_summaries.sh work/fam/*.hex data/prove/countermodel_vectors.hex build/extra_vectors.hex`
  → result files 25, proved facts 79,795, distinct rows 121,437, **contradicted 0** (18 s). Negative test: a fake Theorem record for
  65∧264⊨E2 against the countermodel vectors → flagged (contradicted 1).
- Open facts never tried by Vampire 60 s: 7,322 open, 1,825 already tried → `work/vamp_todo.tsv` 5,497 facts (sha256 1fd3543d…).
- 07:56Z price: 4090 community $0.34/h, availability NONE at MIN_VCPU 24/32, LOW at 16. Pods [], volumes [].
- **07:57:00Z pod `8xybllm1emwy3e` created** ("prover-4", MIN_VCPU=16, vcpuCount 20, cgroup quota 17 CPUs, $0.34/h, stopAt 14:56:59Z,
  in-pod deadline 6.8 h ≈ 14:45Z). Local watchdog deadline 14:51Z (`logs/watchdog4.log`). Worst case 7 h × $0.34 = $2.38.
  Throwaway SSH key for the pod body only (unused); all transfers through the exec API.
- Bundle `work/job4.tgz` (sha256 0aca8fdc…); `pod/prover_setup.sh`: E 3.5.13, Vampire 5.1.0 (7b2f410), Mace4 2009-11A; smoke tests Theorem.
- 08:15:18Z `JOBS=16 bash pod/prover_run4.sh` (new), stop_epoch 14:15Z. `pod/auto_finish4.sh` (from auto_finish.sh) copies
  `res/raw4_v60.jsonl` to `work/pod4_res/` every 20 min; final fetch, sha256 and terminate at "stage 4 done" or 14:30Z.
- 13:56:46Z "stage 4 done": 5,497 in 20,488 s. 13:57Z auto_finish: final fetch, sha256 equal on both ends
  (5ce2fa39…), terminate HTTP 204; watchdog saw the pod gone. No pod of this project left. Volumes [].
- Result `work/pod4_res/raw4_v60.jsonl`: 5,403 Unknown, 87 CounterSatisfiable, 7 Theorem, all with C = E2 (collapse).
  Leads E73∧E124 and E206∧E274: Timeout again.
- Cost: billing API shows pod 8xybllm1emwy3e $1.715 for 17,938 s (to about 13:00Z); runtime 07:57:00–13:57:05Z ≈ 6.0 h
  → ≈ $2.07. Project total ≈ $6.50.
- Fold-in: `src/final_summaries.sh` now also reads `work/pod4_res/raw4_v60.jsonl` (previous `data/prove` kept in
  `work/prove_prev_2026-12-15/`; log `work/final_stage4.log`). Minimal collapse: proved 35,272, refuted 5,277, open 4,670
  (Mace4-exhausted 9–16: 53). Sample and order 3 unchanged. Strongest collapse: proved 286,452, refuted 5,290, open 4,672.
  Distinct facts 97,676: proved 79,701, refuted 10,747, open 7,228.
  Overlap over 26 files: 79,802 proof records, 10,819 refutation records, 0 both. Row-level check rerun: 0 contradicted.
- Countermodel vectors unchanged (saturations carry no models), so the refined census was not rerun.
  `bash src/make_release.sh`: 66 files, 62 MB. README edited, its SHA256SUMS line refreshed, `shasum -c` 66 OK.
  WRITEUP.md, release/README.md, drafts/zulip.md updated (backups `work/*.prev4.md`).

## 2026-12-16 — finite vs infinite on the 53 Mace4-exhausted collapses (laptop, no pod)

- `m53.tsv`: the 53 open collapse facts that Mace4 exhausted at sizes 9–16 (`release/extra/finite_probe/`).
- `src/finite_probe.py` adds finiteness as FOL axioms: inj ⇔ surj for L_a, R_a, S(x)=x◇x (set LRS), plus
  x↦x◇(x◇x) and x↦(x◇x)◇x (set full). A proof under these axioms holds for every finite magma.
- Controls, Vampire 60 s (`scripts/run_controls.sh` → `controls.jsonl`): 40 Austin implications (seed 20261216):
  LRS 38 Theorem; none 0 Theorem, 10 CounterSatisfiable. 40 refuted collapses with finite countermodels:
  0 proofs under LRS or full.
- Finite phase, 300 s (`scripts/run_main.sh`): vampire-fin-LRS, vampire-fin-full, esched-fin-LRS each 49 Theorem,
  4 Unknown; the same 49. Not proved: (1486,3549), (1519,3918), (2126,3917), (2128,3512).
- Plain Vampire casc 1800 s, no finiteness axioms, 10 jobs: 53/53 Unknown (10,804 s).
- Vampire portfolio casc_sat 600 s, 4 jobs (`scripts/run_sat.sh`): 53/53 Unknown/Timeout (8,399 s).
  A first start with 10 jobs was stopped after a desktop crash, before any record was written.
- Reading: 49 collapses proved for all finite magmas; the infinite case stays open (no proof, no saturation).
- Published copies of `m53.jsonl` and `controls.jsonl` have temporary paths replaced by `TMPDIR/`.

## 2026-12-26 — infinite models (Claude session in a cloud workspace, 2 cores, unattended)

- New folder `infinite/`. E 3.5.13 (same commit), Vampire 5.1.0 (same sha256), Lean 4.36.0, ETP laws at c680a76.
- Linear models over non-commuting coefficients (`nc_groebner`). Controls: 3,022 of 3,026 affine refutations found in the
  right characteristic; 0 models for the 79,701 proved facts. Open facts: 73 refuted (F_2^4: 8, F_5^3: 4, F_5^2: 1, the
  rest affine mod p for p = 67–193). `linear_primes.py` + `linear_candidates.py`: no linear model over any field for the
  other 7,155, the 53 pairs included.
- Greedy completion (`greedy_complete`). Controls at 60 ms: 6,000 proved facts → 4,161 PROVED, 0 MODEL; 10,747 refuted
  facts → 4,607 MODEL, 0 PROVED. Final version: 5,472 PROVED, 0 MODEL and 5,165 MODEL, 0 PROVED. Open facts: 1,944 models at 100 ms, 2,435 distinct after two larger passes.
- Third-law search: 453 more. Laws with the highest yield: E43, E3, E1691, E4135, E40. Yield measured on 90 random open
  facts for each of 1,407 classes: 65 classes with at least one hit.
- Families of forced entries (`WID=2`): E1519 ∧ E3918 and its dual, first with an inductive predicate, then with a
  simpler superset (`IMG=2`). The first version could report a false PROVED (an
  expansion limit dropped hypotheses); found because Vampire could not confirm one derived clause; fixed.
- Horn rules added to the search (`--extra '!abb>a=b'`): 215 more, best rules x◇y=y ⇒ x=y, x◇y=z ∧ y◇z=x ⇒ y=z,
  x◇y=x ⇒ x=y. All 413 rules with at most two body atoms were surveyed on 150 random open facts.
- On the 19 classes left of the 53: every law class, all 413 rules, and for 13 of them about 35,000 pairs of rules or
  law-and-rule combinations: 0 models. Twee 240 s on six of them: no proof.
- `verify_ext.py`: all greedy certificates pass. `verify_sim.py`: all pass. Planted errors are detected.
- Lean: `check_sound` proved; 3,297 bulk certificates pass the kernel.
- Finite status of the greedy refutations (`finite_class.py`, Vampire + LRS, 3 s): 1,883 of 3,096 hold in every finite
  magma. E confirms 80 of 80 drawn at
  random. Of the facts still open, 2,088 of 4,044 do (2 s).
- Strongest collapses without a verdict (33,340): E proves 27,135 and Vampire 3, 2,431 refuted, 3,771 open. No proved pair is
  contradicted by a row of the refined census.
- Random sample of 6,000 untried non-collapse guesses (seed 20261226): 4,045 true, 720 false, 1,235 undecided.
- Cyclotomic scan (e = 2 to q = 700, e = 3 to q = 110, e = 4 to 41, e = 5 at 11, e = 6 to 13): 8 facts, all
  re-checked on full tables.
- Not done: the 36 remaining pairs, a human review, Lean proofs for the finite halves other than E73 ∧ E124.

## 2026-12-26, evening — second pass on the open facts (same workspace, 30 minutes, Claude Fable 5.2)

- New model class: translation-invariant magmas x ◇ y = x·f(x⁻¹y) on the groups Z_m ⋊ Z_r, with a depth-first search
  over f that only fixes the values the laws ask for (`infinite/src/translation_invariant.cpp`). Run on the 1,956 open
  facts not proved for finite magmas: Z5, Z6, Z7, S3 with a budget of 3·10⁵ law instances per fact and group; Z8 to
  Z14, D4, D5, D6, Z2×Z4, Z3×Z3, Z2×Z6 with 4·10⁶; then with 10⁶: Z7⋊Z2, Z15, Z16, Z17, Z19, Z4×Z4, Z8×Z2, Z7⋊Z3, Z23, Z5×Z5, Z25,
  Z5⋊Z4, Z21, Z9×Z3; with 2·10⁶: Z29, Z31, Z27, Z9⋊Z3, Z18, Z20, Z22, Z37, Z9⋊Z2, Z8⋊Z2 (k = 7 and k = 3), Z6×Z3,
  Z10×Z2, Z41, Z13⋊Z3; Z17 again with 8·10⁶.
  **17 facts refuted**: E616 ∧ E4293 ⊭ x = y (Z7), E818 ∧ E4658 ⊭ x = y (Z9), E826 ∧ E2530 ⊭ x = y (Z14), E1023 ∧
  E2743 ⊭ x = y (Z14), E1478 ∧ E1632 ⊭ x = y (dihedral group of order 18), E1478 ∧ E4293 ⊭ x = y (Z9), E1482 ∧ E1488
  ⊭ x = y (Z17), E1482 ∧ E4343 ⊭ x = y (Z17), E1488 ∧ E4343 ⊭ x = y (Z17), E1921 ∧ E2036 ⊭ x = y (dihedral group of
  order 18), E2036 ∧ E4658 ⊭ x = y (Z9), E2041 ∧ E2125 ⊭ x = y (Z17), E2041 ∧ E4608 ⊭ x = y (Z17), E2125 ∧ E4608 ⊭ x
  = y (Z17), E2696 ∧ E4293 ⊭ x = y (Z9), E2862 ∧ E4658 ⊭ x = y (Z7), E3115 ∧ E4343 ⊭ E2644 (Z9).
  Each model was applied to every open fact (1 extra fact, from a mirrored model) and re-checked on its full table by
  `translation_invariant_check.py`: 17 verified, 0 bad. Many searches stopped at the budget, so this is not exhaustive.
- `results/refuted.tsv` (+17 rows, method `translation-invariant`, `holds_in_finite` = `no`), `results/still_open.tsv`
  (−17), `results/translation_invariant_models.jsonl`. Now 3,201 refuted, 4,027 open. `strongest_collapse.tsv.zst` and the
  325,082-guess totals were not recomputed.
- The 36 pairs: Vampire `--mode casc -t 36s` on one pair per class, plain problem (no finiteness axioms): no proof for any of the 19.
- Explicit operations on ℤ, box test only: ax + by + c with (a, b, c) depending on the sign of y − x (209,952
  candidates, `piecewise_linear_integers.cpp`); one of 20 fixed maps (x, 2y + 1, ⌊x/2⌋, …) depending on the parities
  of x and y (160,000), on the sign of y − x (8,000), on sign and one parity, 12 maps (5,971,968), `piecewise_integers.cpp`.
  0 hits on all 4,044 open facts. Both programs find the planted facts of a two-fact test file.
- Fixed in `infinite/README.md`: the command block under "Reproducing" had been re-wrapped into running text.

## 2026-12-26, night — third pass: greedy f on a free group, simulated (same workspace, 40 minutes, Claude Fable 5.2)

- `infinite/src/ti_greedy_sim.cpp`: partial f on reduced words of a free group (`AB=1`: free abelian). Law instances are
  matched against the graph of f with the first variable at the identity; an instance whose only undefined product is
  the top one forces a value; a universally forced value is reported as `RIGID`; more than `MAXD` values as `CASCADE`.
  Arguments: `file steps MAXD work AB vec seed`. With seed 0, each step defines f at the oldest blocked argument. With a
  seed, step 0 defines f at the identity (fresh generator, or the identity with `IDEM=1` in the environment) and every
  second step takes a random word in play or a product of two or three. New values are fresh generators.
  It is a simulation. `SURVIVES` means no contradiction in that run, nothing more.
- Test laws: E4 ∧ E5 `RIGID`; E43, E3, E4512 alone survive with the expected forced values (f(h⁻¹) = h⁻¹f(h) for E43).
- First version (no step at the identity, random products only). The 19 classes: 7 survived (65∧3548, 65∧4629,
  73∧4436, 118∧3318, 124∧4436, 476∧2041, 476∧4629), 12 never. Control on 1,000 proved collapses, 5 orders of 40
  steps: 59 survived at least once, 19 all five; five of those (706∧1023, 1315∧2660, 2240∧2900, 2909∧3345,
  2909∧4157) survived 160 steps in 6 orders and four survived 400 steps, although E proves 706∧1023 and 2909∧4157
  in about 30 lines. Cause: f was never defined at the identity, so instances with equal variables were never tested.
- Second version (the one in the repo). The 19 classes, `100 800 4000000 0 0 seed`, seeds 1 to 10. `IDEM=0`: only
  476∧2041 survives (10 of 10). `IDEM=1`: 14 classes 10 of 10, 1728∧4436 7, 124∧4436 6; never: 476∧2041, 477∧4314,
  1519∧3318. E (`--auto`, 12 s) on A ∧ B ∧ E3 ⊢ x = y: Theorem for exactly these three, no proof for the other 16;
  `greedy_complete` on A, B, E3 (`200 8 200 4000`): PROVED for the same three, LIM:time for the 16.
- Control, second version, 1,000 proved collapses (`40 150 300000`, seeds 1 to 5). Survive k of 5 with `IDEM=0`:
  0: 985, 1: 3, 2: 3, 3: 4, 4: 3, 5: 2. With `IDEM=1`: 0: 979, 1: 2, 2: 2, 3: 4, 4: 4, 5: 9. Better of the two:
  0: 966, 5: 11. Of the five stubborn false survivors of the first version, 2240∧2900 still survives 160
  steps in 3 of 3 orders and 2909∧3345 in 2 of 3.
- The 1,812 pairs A, B of open facts proved for finite magmas, same settings. All 5 orders: 302 with `IDEM=0`, 656
  with `IDEM=1`, 893 with one of the two; 810 never. Of the 36 pairs, 32 survive at least once.
  Table: `infinite/results/ti_greedy_sim.tsv`.
- Certification through `greedy_complete` of the laws that first-version survivors seemed to satisfy (4 classes): 143
  combinations at 3 s, 0 models, 130 PROVED; the 13 left at 45 s: 12 LIM:time, 1 PROVED.
- Not done: the symbolic engine and its checker. Nothing in the result tables changed.
