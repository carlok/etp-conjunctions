# Conjunctions of ETP laws on finite magmas: law vectors, census, prover results

Data release for a census of conjunctions A ∧ B of the 4,694 magma laws of order ≤ 4 of the
Equational Theories Project (ETP), guessed from all magmas of order 2, 3 and 4 plus ETP's finite
magmas of order ≥ 5, then checked by automated provers on subsets.

Every number below comes from a command recorded in `LOG.md` of the source tree; the code that
produced these files is in `src/` and `tests/` there. Data derived from ETP is under Apache-2.0,
as is ETP itself (see `LICENSE`).

**Read this first.**
- A *guess* is a statement that holds on every magma we looked at. Guesses overstate: many are
  false and fail in larger magmas. Only the facts marked *proved* are theorems.
- *Open* means that neither a proof nor a countermodel was found within the limits used. It does
  not mean true, and it does not mean the implication holds only for finite magmas.
- No novelty claim. Conjunctions of ETP laws have been discussed on the ETP Zulip
  (Le Floch's 59 classes for order ≤ 2, 2025-09-21) and in arXiv:2609.39872; parts of order ≤ 3
  are reported as work in progress by other ETP members. Nothing here is claimed to be new.

## Contents

| path | what |
|---|---|
| `vectors/n2_full.bin.zst`, `n3_full.bin.zst`, `n4_full.bin.zst` | every distinct 4,694-bit law vector of the magmas of order 2, 3, 4, with multiplicity and the lexicographically smallest table (LVEC format below) |
| `extra/etp_extra_magmas.tsv` | 564 distinct finite magmas of order 5–197 collected from the ETP repository, with law vectors |
| `extra/families/*.tsv.zst` | distinct law vectors of structured families of order 5–8 (translation-invariant, affine, f(x)+g(y) mod n) |
| `extra/peer_mace14/` | Mace4 inputs and outputs (sizes 2–14) for 8 open collapse facts of order ≤ 3; two of them contain the size-13 countermodels |
| `extra/finite_probe/` | the 53 Mace4-exhausted collapses run with finiteness axioms (injective ⇔ surjective) and without: `summary.tsv` (one line per pair), `m53.jsonl` (every run, proofs included; temporary paths replaced by `TMPDIR/`), controls `austin40.tsv`, `neg40.tsv`, `controls.jsonl`, run scripts. 49 collapses are proved for all finite magmas; for infinite magmas all 53 are still open (WRITEUP.md) |
| `census/census_meta.txt` | the 1,415 ETP equivalence classes (representatives, class of every law, implied classes) |
| `census/rows_summary.txt` | per-source row counts and consistency checks of the census run |
| `census/pairs_emergent.tsv.zst` | the census table: one line per incomparable class pair with a guessed emergent law |
| `census/base_facts.tsv.zst` | the minimal guesses obtained by descent (the proving targets) |
| `census/descent_map.tsv.zst` | for every strongest guess, the base fact its descent ends at |
| `census/order2_validation.json` | the order ≤ 2 check against Le Floch's 59 classes |
| `census_refined/…` | the same census rerun with the families and every verified countermodel found by the provers (`countermodel_vectors.hex`: their distinct law vectors) |
| `results/collapse.*` | prover results on all 45,219 minimal collapse guesses A ∧ B ⊨ E2 |
| `results/sample.*` | prover results on a stratified random sample of 1,000 minimal non-collapse guesses |
| `results/order3.*` | prover results on every strongest guess whose two laws have order ≤ 3 and that was not already proved through its base fact (51,468) |
| `results/facts_attacked.tsv`, `results/order3_attacked.tsv` | the fact lists given to the provers |
| `results/strongest_status.*` | the status of every one of the 4,407,711 strongest guesses, directly or through its base fact |
| `MANIFEST.txt` | tool versions, ETP commit, machines |
| `SHA256SUMS` | checksums of every file in this release |

## Numbers

From `vectors/`: orders 2, 3, 4 have 16, 19,683 and 4,294,967,296 labelled tables and 10, 2,639 and
558,193 distinct law vectors.

From `census/` (orders 2–4 plus ETP's 564 extra magmas; 558,767 distinct rows): of the 971,963 incomparable
class pairs, 947,131 have at least one emergent guess, and 325,082 of them collapse (no row satisfies both
laws). There are 4,407,711 strongest guesses (325,082 collapse) and, after descent, 1,825,912 base facts
(45,219 collapse).

From `results/` (E 3.5.13, Vampire 5.1.0, Mace4 2009-11A):

| set | facts | proved | refuted | open | open, Mace4 exhausted at sizes 9–16 |
|---|---|---|---|---|---|
| minimal collapse guesses | 45,219 | 35,272 | 5,277 | 4,670 | 53 |
| sample of minimal non-collapse guesses | 1,000 | 546 | 324 | 130 | 5 |
| strongest guesses with both laws of order ≤ 3, not proved via descent | 51,468 | 43,883 | 5,155 | 2,430 | 469 |

Stage 3 (2026-12-15) ran on the 10,637 facts still open after stage 2:
- affine families mod n = 9–64 and over GF(q) (`extra/families/affine9_64`, `gfaffine`): 2,971 refutations
- Mace4 at sizes 9–16, 20 s each: 1,559 countermodels
- E 60 s on all 10,637: 43 proofs, 250 saturations
- Vampire 60 s on 1,777 of E's leftovers: 18 saturations

Stage 4 (2026-12-15) ran Vampire 60 s on the other 5,497 open facts, so every open fact has had
Vampire at 60 s: 7 proofs and 87 saturations, all on collapse guesses.

Countermodels range from size 5 to 61. The last column says nothing about models larger than 16, or
infinite ones. Two idempotent models of size 13 (for E65 ∧ E264 and E75 ∧ E261; Mace4 inputs and
outputs in `extra/peer_mace14/`) refuted 298 open collapse facts before stage 3. For E73 ∧ E124 and
E206 ∧ E274, Mace4 exhausted every size up to 16. E and Vampire, at 60 s each, found no proof (Vampire
timed out on both).

The sample, by support |S(A,B)| (proved / refuted / open, 250 facts per bucket): 1: 159 / 33 / 58;
2–9: 98 / 114 / 38; 10–99: 120 / 105 / 25; ≥ 100: 169 / 72 / 9. At support 2–99, at least 43 % of
the minimal non-collapse guesses are false (219 of 500 refuted). The sample is stratified, so its overall
32 % is not a population rate.

Strongest guesses (`results/strongest_status.summary.txt`):
- **Collapse.** 286,452 of the 325,082 collapse guesses are proved (88.1 %), so for those pairs only the
  trivial magma satisfies A ∧ B. 5,290 are refuted, and 4,672 are open.
- **Order ≤ 2.** Every strongest guess between laws of order ≤ 2 is settled: 508 guesses, 496 proved,
  12 refuted.
- **Largest law order 3.** Collapse: 3,415 proved, 20 refuted, 4 open. Non-collapse: 43,300 proved,
  5,123 refuted, 2,426 open.
- **Untried.** 4,016,458 non-collapse guesses with a law of order 4 were not attacked.

The refined census (`census_refined/`) adds all the family vectors and the 1,171 distinct countermodel
vectors, for 649,253 rows in all. It has 319,140 collapse pairs and 1,830,613 base facts.

## Definitions

- **Law vector** of a magma M: bit k−1 is set iff ETP law E_k holds in M (k = 1..4694).
- **Class**: ETP's 4,694 laws fall into 1,415 equivalence classes under ETP's proved implication
  graph (`data/full_entries.json` at the pinned commit, `proven: true` entries only, finite-only
  implications excluded, closed under transitivity and duality). A class is named by its smallest law id.
- **Incomparable pair** {A, B}: neither class implies the other. There are 971,963.
- **Support** S(A,B): the distinct law vectors (over all sources) in which A and B both hold.
  The 1-element magma is left out, since it satisfies every law.
- **Guess** G(A,B): the classes true in every vector of S(A,B). **Emergent**: Em(A,B) = G(A,B)
  minus the classes implied by A or by B in ETP's graph. **Strongest**: the members of Em(A,B)
  not implied by another member.
- **Collapse**: S(A,B) is empty, so the guess is A ∧ B ⊨ E2 (x = y): only the trivial magma
  satisfies both laws, on our data.
- **Descent and base facts**: a fact (A,B,C) is proved by a proof of (A′,B,C) whenever A ⇒ A′ in ETP's
  graph. From every strongest fact, the census replaces A or B by an immediate consequence while
  the weaker pair is still incomparable and still guesses C, until no such step exists. The end
  points are the *base facts*; proving all base facts would prove every strongest guess.

## File formats

**LVEC (`vectors/*.bin`, little-endian).** Header of 28 bytes: magic `LVEC`, then u32 version = 1,
u32 n, u32 mode (0 = all labelled tables enumerated), u32 nwords = 147, u64 D (number of records).
Then D records of 604 bytes: u32 vec[147] (law E_k is bit (k−1) mod 32 of word ⌊(k−1)/32⌋),
u64 count (number of labelled n×n tables with this vector), u64 rep (lex index of the smallest such
table: the table read row-major as a base-n number, entry (0,0) most significant; entry (a,b) is
a ◇ b). Records are sorted by rep. Counts sum to n^(n²).

**`census/pairs_emergent.tsv`**: `repA repB |S| collapse |Em| strongest` (strongest: comma-separated
class representatives).

**`census/base_facts.tsv`**: `repA repB repC support flags covered`; flags bit 0 (bit 1) set means
C is not refuted for A (for B) alone by our finite data although ETP refutes it; covered is the
number of strongest facts whose descent ends here.

**`census/descent_map.tsv`**: `repA repB repC baseA baseB`, one line per strongest guess.

**`results/*.status.tsv`**: `A B C status method …` with status `proved` (E or Vampire proof),
`refuted` (a finite countermodel checked by an independent evaluator, or a saturation: SZS
CounterSatisfiable from E or Vampire, which comes without a model), or `open`.
For open facts, method lists every attempt as `prover:timeout:outcome`; `mace4:5:Unknown/exhausted` means
Mace4 searched sizes 5–8 completely without finding a countermodel. `*.proofs.jsonl` holds the proof
objects, and `*.refutations.jsonl` holds the countermodels. Countermodels are row-major tables with entry
(a,b) = a ◇ b. A propagated refutation also records the fact whose search found the model (`via`), and a
family refutation records its family parameters.

**`results/strongest_status.tsv`**: `repA repB repC baseA baseB status`. The status is `proved` when the
guess or its base fact is proved. It is `refuted` or `open` when the guess itself was attacked. Otherwise
it is `base-refuted` or `base-open` (the base fact was attacked; this says nothing definite about the
guess), or `untried`.

## Checks that passed

- Law evaluator against all 1,341 tables with `Proves` lists in ETP's `All4x4Tables` data (orders 2–197):
  0 mismatches. Computed duals equal ETP's `duals.json` for all 4,694 laws.
- ETP graph: 8,178,279 true implications, as in the ETP paper; 0 unresolved pairs after duality.
- Counts of the GPU sweep: 16, 19,683 and 4,294,967,296 tables. An independent CPU sweep over the
  178,981,952 isomorphism classes of order 4 (A001329), weighted by orbit size, gives byte-identical
  vector files.
- Order ≤ 2: the census restricted to laws E1–E46 gives Le Floch's 59 classes and all 129 generating
  implications, with 0 disagreements with ETP's graph.
- 55 ∧ 100 ⊨ E3 is among the guesses (support 1, strongest E4 ⇒ E3). E proves both 55 ∧ 100 ⊨ E4 and
  ⊨ E3, and Vampire proves ⊨ E4.
- Every one of the 9,643 countermodels (Mace4, propagated and family) was re-evaluated by the independent
  tree-walking evaluator (A and B hold, C fails): 0 failures.
- No fact has both a proof and a countermodel or saturation: over all 26 result files, 79,802 proof
  records and 10,819 refutation records share no fact.
- None of the 121,437 distinct refuting rows (family vectors, countermodels, ETP extra magmas)
  satisfies A and B but not C for any of the 79,802 proved facts. A planted false fact is flagged.
- The family vectors agree with the independent evaluator on all tables of ti5, ti6, affine7, affine8
  and fg4.

## Credits

The laws, the implication graph, the extra finite magmas and the refutation tables come from the
Equational Theories Project (https://github.com/teorth/equational_theories, Apache-2.0), led by
Terence Tao, and its many contributors. The question of classifying conjunctions, the order ≤ 2
result (59 classes) and the incomparable-pair counts come from Le Floch's posts on the ETP
Zulip and from arXiv:2609.39872.

The code, runs and write-up were done with an AI coding assistant (Claude Code), directed and
reviewed by Carlo Perassi.
