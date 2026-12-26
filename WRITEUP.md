# Conjunctions of ETP laws on magmas of order ≤ 4: a census of guesses, and what provers say about them

Carlo Perassi, 2026-12-13. Working notes, not a paper. Every number has a command in `LOG.md`.

The code, runs and write-up were done with an AI coding assistant (Claude Code), directed and reviewed by Carlo Perassi.

## Caveats first

- **Guesses overstate.** A guess A ∧ B ⊨ C means only that C holds in every magma we looked at that
  satisfies A and B. Many guesses are false; the sample below shows how many.
- **Open is not true.** A fact counts as open when neither a proof nor a countermodel turned up within the
  limits used. It is not evidence of an implication, and not evidence that the implication holds only
  for finite magmas.
- **No novelty claim.** Conjunctions of ETP laws were raised on the ETP Zulip (Le Floch, September 2025,
  with the 59 classes of order ≤ 2) and in arXiv:2609.39872, which reports preliminary work and other
  ETP members' work in progress on order ≤ 3. This note does not claim any result is new.

## What was computed

- The law vector (4,694 bits) of every magma of order 2, 3 and 4. Order 4 has 4,294,967,296 tables and
  558,193 distinct vectors.
- For each of the 971,963 incomparable pairs of ETP classes, the laws that hold in every row satisfying
  both, minus what either law already implies in ETP's graph. That gives 4,407,711 strongest guesses, of
  which 325,082 are collapses (A ∧ B ⊨ x = y).
- Proofs and countermodels for three sets of guesses:
  - all 45,219 minimal collapse guesses
  - a stratified sample of 1,000 minimal non-collapse guesses
  - every guess between laws of order ≤ 3 not already settled (51,468)
- Everything else (4,016,458 non-collapse guesses involving a law of order 4) is a guess only.

## Method

1. **ETP data.** Laws E1–E4694 and the implication graph from ETP at commit `6f6814bd` (2026-12-12):
   `proven: true` entries of `full_entries.json`, closed under transitivity and duality; finite-only
   implications left out. This gives 8,178,279 true implications (ETP's own count), no unresolved
   pair, 1,415 classes and 971,963 incomparable class pairs. The Zulip thread gives 971,983 for order ≤ 4,
   marked "I think"; the counts for orders ≤ 1, 2, 3 (1, 162, 9,472) agree.
2. **Law compiler.** Each law becomes one of 34 shape pairs plus a leaf-to-variable map. A table
   satisfies a law if both sides agree on every assignment (up to n^6). Checked against all 1,341
   tables with `Proves` lists in ETP's `All4x4Tables` data (orders 2–197): 0 mismatches.
3. **Law vectors.** Every labelled magma of order 2, 3 and 4 (16 + 19,683 + 4,294,967,296 tables) on one
   RTX 4090, deduplicated by vector: 10, 2,639 and 558,193 distinct vectors. An independent CPU run
   over canonical forms (178,981,952 tables up to isomorphism, weighted by orbit size) gave
   byte-identical records.
4. **Census.** Rows are the distinct vectors of orders 2–4 plus ETP's 564 finite magmas of order ≥ 5.
   For every incomparable pair, G(A,B) is the set of classes true in all rows that satisfy A and B, and
   the emergent part Em(A,B) drops what A or B already implies. Collapse means no row satisfies both.
5. **Proving targets.** Each strongest emergent fact (A,B,C) is pushed down along immediate ETP
   implications A ⇒ A′ while the weaker pair still guesses C. A proof of the end point proves the
   original. This "descent" turns 4,407,711 strongest facts into 1,825,912 base facts, 45,219 of them
   collapses.
6. **Provers.**
   - **E** (`--auto`, 2 s CPU) runs on every fact attacked.
   - **Mace4** (sizes 5–8, 5 s) runs on what E left open. Each model's full law vector is checked by an
     independent tree-walking evaluator, then applied to every other pending fact. Structured families of
     order 5–8 (`x + f(y−x)`, `ax + by + c`, `f(x) + g(y)` mod n; 142,620 distinct vectors) are a second
     source of countermodels.
   - **E** (`--auto-schedule`, 60 s) and **Vampire** (`--mode casc`, 60 s wall) run on all 154 sample facts
     still open and on a random 1,000 of the 8,188 open collapse facts. Both then run for 600 s on 24
     survivors. The full 60 s pass on all open facts was dropped after its yield was measured; see below.
   - A saturation (SZS CounterSatisfiable from E or Vampire) counts as a refutation without a finite model.
7. **Order ≤ 3.** Every strongest guess between laws of order ≤ 3 that its base fact does not already
   prove (51,468) went through E 2 s, the families and Mace4 directly, without descent.

## Results

After stages 3 and 4 (2026-12-15; see below):

| set | facts | proved | refuted | open | open, Mace4 exhausted at sizes 9–16 |
|---|---|---|---|---|---|
| minimal collapse guesses | 45,219 | 35,272 | 5,277 | 4,670 | 53 |
| sample of minimal non-collapse guesses | 1,000 | 546 | 324 | 130 | 5 |
| order ≤ 3 strongest guesses not proved via descent | 51,468 | 43,883 | 5,155 | 2,430 | 469 |

Stage 3 ran on the 10,637 facts still open after stage 2:
- affine families: x◇y = ax + by + c mod n for n = 9–64 (5,489 distinct vectors) and over GF(q) (441); these
  refuted 2,971 facts
- Mace4 at sizes 9–16, 20 s each: 1,559 countermodels
- E 60 s on all 10,637: 43 proofs, 250 saturations
- Vampire 60 s on 1,777 of E's leftovers: 18 saturations (the pod stopped before Vampire finished)

Stage 4 ran Vampire 60 s on the other 5,497 open facts, so every fact still open has now had Vampire at
60 s: 7 proofs and 87 saturations, all on collapse guesses. The sample and order-3 sets did not change.

Countermodels now range from size 5 to 61. Larger and infinite models are still not excluded. Before
stage 3, another session found idempotent size-13 models for E65 ∧ E264 and E75 ∧ E261. Those models
refuted 298 open collapse facts, 266 of which had no model of size ≤ 8.

Two collapse guesses of order ≤ 3 stand out. For E73 ∧ E124 and for E206 ∧ E274, Mace4 exhausted every
size up to 16 without a nontrivial model. Neither E nor Vampire found a proof at 60 s (Vampire timed out on
both, once on the Mac and again in stage 4).

- **Collapse.** 286,452 of the 325,082 collapse guesses (88.1 %) are proved through descent. For those
  pairs of laws, only the one-element magma satisfies both. 5,290 are refuted; 4,672 strongest collapse
  guesses remain open.
- **Order ≤ 2.** All 508 strongest guesses between laws of order ≤ 2 are settled: 496 proved, 12 refuted.
- **Order 3.** Pairs whose larger law has order 3:
  - collapse: 3,415 proved, 20 refuted, 4 open
  - non-collapse: 43,300 proved, 5,123 refuted, 2,426 open
- **How often a guess is wrong.** In the non-collapse sample, 324 of 1,000 minimal guesses (32 %) are
  refuted. The sample is stratified with 250 per support bucket, so 32 % is not a population rate. It
  depends strongly on support:

  | support | proved | refuted | open |
  |---|---|---|---|
  | 1 | 159 | 33 | 58 |
  | 2–9 | 98 | 114 | 38 |
  | 10–99 | 120 | 105 | 25 |
  | ≥ 100 | 169 | 72 | 9 |

  Support 1 has the fewest refutations and the most open facts.
- **Totals.** The three sets hold 97,676 distinct facts: 79,701 proved, 10,747 refuted, 7,228 open.
- **Consistency.** No fact has both a proof and a countermodel or saturation (checked over all 26 result
  files: 79,802 proof records, 10,819 refutation records, 0 overlaps). All 9,643 countermodels pass the
  independent evaluator. None of the 121,437 distinct refuting rows (families, countermodels, ETP extra
  magmas) satisfies A and B but not C for any proved fact (`src/check_rows_vs_proved.py`; a planted false
  fact is flagged).

The open lists (`results/*.open.tsv`) are candidates for implications that might hold for finite magmas
only, or that are simply hard. The census alone cannot tell them apart. The next section tests 53 of them.

### Finite or infinite: the 53 Mace4-exhausted collapses (added 2026-12-16)

The 53 open collapse facts for which Mace4 finds no nontrivial model at sizes 9–16 were given to the provers again.
This time the problem included axioms that hold in every finite magma: a map from a finite set to itself is
injective if and only if it is surjective. The axioms cover the left and right translations y ↦ a◇y and y ↦ y◇a and
the squaring map x ↦ x◇x (set LRS). A second set adds x ↦ x◇(x◇x) and x ↦ (x◇x)◇x (set full). A proof with these
axioms proves the implication for every finite magma, but not for infinite ones (`src/finite_probe.py`).

- Controls (Vampire, 60 s). Positive: 40 implications that ETP lists as holding only for finite magmas
  (`Austin_implications.txt`). With LRS, 38 of 40 are proved. Without it, 0 are proved and 10 are shown to have a
  model. Negative: 40 collapses with a known finite countermodel. With LRS or full, 0 are proved.
- **49 of the 53 collapses are proved for all finite magmas.** Vampire with LRS, Vampire with full, and E with LRS
  each give a proof at 300 s, for the same 49. These include E73 ∧ E124 and E206 ∧ E274.
- Without the finiteness axioms, Vampire (1,800 s) proves none of the 53. Its satisfiability schedule (600 s)
  finds no model for any of them. So whether these 49 also collapse in infinite magmas is still open. Several of
  the laws involved (65, 73, 124, 206, 476, 1518) are of Austin type: ETP gives nontrivial infinite models for
  them, while their finite models are left quasigroups. That fits finite-only collapses, but none was shown here.
- Four pairs remain open with no result of any kind: (1486, 3549), (1519, 3918), (2126, 3917), (2128, 3512).

**Update 2026-12-26.** 17 of the 53 pairs have infinite models, so 13 of the 49 are now known to be finite-only collapses.
They include E73 ∧ E124 and E206 ∧ E274. The other four are the pairs above with no result. The remaining 36 are still
open for infinite magmas. See `infinite/README.md`; the numbers in this file and in `release/` were not changed.

Data: `release/extra/finite_probe/` (`summary.tsv` has one line per pair; `m53.jsonl` holds every run, with the
proofs).

## What did not work, and the GPU question

- **The GPU was useful but not necessary.** The order-4 sweep took a 98 s kernel on one RTX 4090. An
  independent CPU sweep over the 178,981,952 isomorphism classes took 12 min 37 s on a laptop and gave
  byte-identical vectors. Order 5 is out of reach by brute force: 5^25 ≈ 3·10^17 tables, about 240 years
  at the GPU's 4·10^7 tables/s.
- **More magmas help little. Targeted countermodels help a lot.** The 142,620 family vectors of order 5–8
  cut the total size of the non-collapse guess sets by 1.1 %, about 21 facts per vector. The first 51
  Mace4 models removed about 3,400 facts each.
- **Longer prover runs on the hard remainder.** E at 60 s resolved 2 of 154 open sample facts and 46 of
  1,000 open collapse facts (7 proofs, 39 saturations). Vampire at 60 s proved 0 of 20 in a probe and 2 of
  the 154 sample facts. In the 1,000 collapse subset it found 6 proofs, all also found by E, and 19
  saturations E had missed. E at 60 s proved 0 of 48 open order-3 facts
  without a model of size ≤ 8. The 600 s passes resolved none of their 24 facts. The full 60 s pass over
  all ~8,300 open facts (8,342 × 60 s ÷ 24 jobs ≈ 5.8 pod-hours per prover) was therefore not run.
- **Mace4 stopped too early at size 8.** Stage 3 confirmed it. Larger affine families and Mace4 at sizes 9–16
  refuted far more open facts than 60 s of E did (see Results).
- **Not done.** No Lean certificates. No 600 s pass beyond the 24 facts. The order-4 non-collapse guesses outside the sample are unattacked.

## Cost

- GPU sweep: $0.065 (678 s on a community RTX 4090).
- Prover pod: about $0.92 (2 h 40 min, 24 CPU jobs; the GPU was idle).
- A pod created with too few CPUs and deleted at once: $0.003.
- Stage 3 prover pod: $3.44 (about 10 h at $0.34/h). The Mac
  slept during the run, so the last results copied back are from 2026-12-14 16:43Z. The pod then deleted
  itself on its own deadline.
- Stage 4 prover pod (Vampire only): about $2.07 (6.0 h at $0.34/h, 16 jobs; $1.72 billed by 13:58Z, with
  the last hour not yet in the billing data). Results copied back complete, sha256 equal on both ends.
- Total about $6.50. After stage 4 the API listed no pods of this project and no volumes.

## Credits

ETP (https://github.com/teorth/equational_theories, Apache-2.0) and its contributors for the laws, the
graph and the finite magmas; Le Floch for the question, the order ≤ 2 classification and the pair counts.
