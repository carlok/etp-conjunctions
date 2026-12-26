# Infinite models for conjunctions of ETP laws

Added 2026-12-26. This folder takes the facts A ∧ B ⊨ C that the census left open and looks for models that Mace4, E
and Vampire do not find: infinite ones built greedily, linear ones over non-commuting coefficients, and large finite
ones with a lot of symmetry.

The work was done by an AI assistant (Claude) in one unattended session, on a two-core machine. It has not been
reviewed by a human yet.

## Results

**The question left open on 2026-12-16.** 49 collapses were proved for all finite magmas, and the infinite case was
open. For E73 ∧ E124 (and its dual E206 ∧ E274) the answer is now known: there is a model on ℕ, so the collapse is
true for finite magmas and false in general. Both halves are proved in Lean (`lean/Headlines.lean`).

- Of the 53 pairs in `release/extra/finite_probe/`, **17 have an infinite model**. 13 of them are among the
  49 that collapse in every finite magma. The other four are the pairs that had no result of any kind: (1486, 3549),
  (1519, 3918), (2126, 3917), (2128, 3512).
- The other 36 pairs (19 up to duality) are still open for infinite magmas.

**The open lists.** Distinct facts open in `release/results/*.open.tsv`: 7,228.

| set | open before | refuted here | still open |
|---|---|---|---|
| minimal collapse guesses | 4,670 | 1,364 | 3,306 |
| order ≤ 3 strongest guesses | 2,430 | 1,788 | 642 |
| sample of non-collapse guesses | 130 | 51 | 79 |
| distinct facts | 7,228 | **3,201** | 4,027 |

By method: 2,435 greedy models from A and B alone, 453 found by adding a third law to the search, 215 found
by adding a short rule or widening a family of forced entries, 73 linear models, 8 cyclotomic models,
17 translation-invariant models (second pass, below). None of
the 7,228 facts was proved true.

**Second pass, same day (30 minutes).** Translation-invariant magmas x ◇ y = x·f(x⁻¹y) on small groups
(`src/translation_invariant.cpp`, a depth-first search over f) refute 17 more facts, all with finite models: E616 ∧
E4293 ⊭ x = y (Z7), E818 ∧ E4658 ⊭ x = y (Z9), E826 ∧ E2530 ⊭ x = y (Z14), E1023 ∧ E2743 ⊭ x = y (Z14), E1478 ∧ E1632
⊭ x = y (dihedral group of order 18), E1478 ∧ E4293 ⊭ x = y (Z9), E1482 ∧ E1488 ⊭ x = y (Z17), E1482 ∧ E4343 ⊭ x = y
(Z17), E1488 ∧ E4343 ⊭ x = y (Z17), E1921 ∧ E2036 ⊭ x = y (dihedral group of order 18), E2036 ∧ E4658 ⊭ x = y (Z9),
E2041 ∧ E2125 ⊭ x = y (Z17), E2041 ∧ E4608 ⊭ x = y (Z17), E2125 ∧ E4608 ⊭ x = y (Z17), E2696 ∧ E4293 ⊭ x = y (Z9),
E2862 ∧ E4658 ⊭ x = y (Z7), E3115 ∧ E4343 ⊭ E2644 (Z9). The models are in
`results/translation_invariant_models.jsonl`, and `src/translation_invariant_check.py` re-checks them on full tables
with every variable free. These rows have `holds_in_finite` = `no` in `results/refuted.tsv`. The table above includes
them; the numbers under "All collapse guesses" below were not recomputed.

The same pass found nothing for the 36 pairs: Vampire in CASC mode, 36 s on one pair of each of the 19 classes,
without the finiteness axioms: no proof for any of the 19. Explicit operations on ℤ, chosen piece by piece by the
parities of x and y and the order of x and y (`src/piecewise_integers.cpp` and `src/piecewise_linear_integers.cpp`,
6,349,920 candidates, tested on a box of integers): for none of the 4,044 facts open at the time does a candidate
satisfy A and B and violate C.

**Third pass, same day (40 minutes): a simulation, not a proof.** `src/ti_greedy_sim.cpp` simulates the greedy
construction of a translation-invariant magma x ◇ y = x·f(x⁻¹y) on a free group, the infinite version of the second
pass. Here f is a finite partial map on reduced words. A run first fixes f at the identity, either to a fresh
generator or to the identity itself, which makes x ◇ x = x. Then each step gives f one more value, a fresh generator,
at a blocked argument or at an arbitrary word already in play, and adds the values the two laws force until nothing
changes. A contradiction rules out that order of choices only, and a run without one proves nothing.

On the 19 classes of the 36 pairs, over 10 random orders of 100 steps: with x ◇ x = x, 14 classes survive every order,
(1728, 4436) survives 7 and (124, 4436) survives 6, while (476, 2041), (477, 4314) and (1519, 3318) never survive.
With a fresh value at the identity, only (476, 2041) survives, in every order. E agrees on the idempotent side: in 12
s it proves that exactly those three classes collapse once x ◇ x = x is added, and it proves nothing for the other 16.
So the simulation points to idempotent translation-invariant models for 16 classes, to a non-idempotent one for E476 ∧
E2041, and to nothing for (477, 4314) and (1519, 3318).

How much a surviving run means was measured on 1,000 collapses that the census already proves, where no model exists
(5 random orders of 40 steps, both starts): 966 never survive and 11 survive all 5 orders of one start. Of the 1,812
pairs A, B behind the open facts that are proved for finite magmas, 893 survive all 5 orders of one start (49%,
against 1.1%) and 810 never survive; `results/ti_greedy_sim.tsv` has the counts. That gap suggests that much of the
open list has translation-invariant infinite models. But the control collapses are ones a prover finds easily, so the
comparison may flatter the simulation, and for a single pair a surviving run is weak evidence. A first version of the
program, which never fixed f at the identity, let five proved collapses survive 400 steps.

No survivor was certified. With x ◇ x = x as a third law, `greedy_complete` runs out of time (4 s) on all 16 classes.
The laws that surviving runs of the first version seemed to satisfy were also given to it with A and B: 143
combinations at 3 s gave no model and 130 proofs of collapse, so most of those laws were artefacts of a partial f, and
the 13 left, at 45 s, gave 12 timeouts and one more collapse. A proof needs the engine that this pass did not build: a
symbolic extension lemma for f, with its own checker.

**How many of these hold for finite magmas?** With the finiteness axioms of `src/finite_probe.py` (set LRS), Vampire
proves 1,883 of the 3,096 facts with a greedy model for every finite magma, within 3 s each. For collapses it is
982 of 1,273. So most of these facts are true for finite magmas and false in general. The same holds for what
is left: 2,088 of the 4,027 facts still open are proved for all finite magmas, so no finite model search can refute
them.

**All collapse guesses.** The census has 325,082. Most of those without a verdict had never been given to a prover
themselves: only a weaker base fact had been tried.

| | release | now |
|---|---|---|
| proved | 286,452 | 313,590 |
| refuted | 5,290 | 7,721 |
| open | 33,340 | 3,771 |

E proves 27,135 of them, most in milliseconds (`--auto`, 0.35 s or 2 s), and Vampire three more. The proof objects
were not stored. Of the new refutations, 1,094 were already implied by the extra rows of the refined census. With
both laws of order ≤ 3, one collapse guess is left up to duality: E63 ∧ E167 (dual E167 ∧ E271). Vampire proves it
for all finite magmas.

**How often is a guess wrong?** 6,000 facts drawn uniformly from the 4,016,458 non-collapse guesses never tried: at
least 67.4 % ± 1.2 are true and at least 12.0 % ± 0.8 are false (95 % intervals); 20.6 % stay undecided. The 32 % in
`WRITEUP.md` comes from a stratified sample of *minimal* guesses and measures something else.

**A question from the ETP Zulip.** B. Le Floch asked how to refute E3 ∧ E73 ⊨ E125, which holds for finite magmas
(#Equational > Infinite counterexamples, 2025-09-29). The archived thread has no answer. The greedy engine finds a
model with three rules, checked in Lean (`ETP.n_3_73_125`). His second question, about two longer laws, was tried
without success.

## How it works

**Greedy models.** Write a partial operation as a relation R(x, y, z), "x ◇ y = z". Each law becomes a rule: when
the inner products are defined, the last product is defined and equal to the right value. Now take an undefined
product a ◇ b, set it to a new element c, and add every entry the rules force. For E73 ∧ E124 these are

- a ◇ c = d, if d ◇ a = b
- d ◇ c = b, if d ◇ b = a
- c ◇ c = c

Two more rules, both consequences of the laws, keep this free of clashes: x ◇ x = x, and x ◇ y = x' ◇ y only if x =
x'. Any partial magma that satisfies the four rules can then be extended by one product, again and again, and the
limit is a model. `src/greedy_complete.cpp` finds the extra rules and forced entries automatically. Extra
restrictions can be added to the search: a third law, or a rule such as "x ◇ y ≠ y". They only have to be
consistent. If the forced entries form an infinite but regular family, it can describe them by an inductive
predicate, or enlarge the family to something simpler (options `WID`, `IMG`). E1519 ∧ E3918 needs one of the two.

**Linear models.** x ◇ y = ax + by, where a and b are linear maps that need not commute. A law holds if and only if
certain polynomials in a and b vanish, and a non-commutative Gröbner basis decides whether that is possible. The
prime fields that could behave differently from ℚ are found by comparing pivots under several term orders, and each
is tested. So for the 7,228 open facts the question is closed: 73 have a linear model (without constant term)
over some field and the others have none. In particular none of the 53 pairs has one.

**Cyclotomic models.** x ◇ y = x + c(y − x) on F_q, where c depends only on the coset of y − x. Few hits.

## What was checked, and how

| claim | check |
|---|---|
| greedy refutations | exhaustive case check of the extension step (`src/verify_ext.py`, separate code), simulation that re-tests the law instances after every step (`src/verify_sim.py`), and the Lean kernel for 3,101 of 3,103 |
| E73 ∧ E124, E1519 ∧ E3918 | hand-written Lean proofs |
| linear and cyclotomic models | full multiplication tables for the open facts; matrix identities for the strongest collapses |
| finite collapses and implications | Vampire; E confirmed a random 80 of 80 |
| engine soundness | final version, 60 ms: 0 of 6,000 proved facts got a model (5,472 were proved again), 0 of 10,747 refuted facts got a proof |
| linear engine soundness | no model for any of the 79,701 proved facts; 3,022 of 3,026 known affine refutations found (the other 4 need coefficients mod p²) |

`lean/Check*.lean` is a certificate checker with a soundness proof: if `check A B C cert` evaluates to `true`, some
magma satisfies A and B but not C. The kernel does the evaluation (`decide +kernel`), so the theorems depend only on
`propext`, `Classical.choice` and `Quot.sound`. The 2 greedy refutations without a
Lean proof, (1023, 1931) and (1313, 3149), have certificates that were too large for Lean on this machine; they
passed the two Python checks. Lean also
certifies 189 further strongest collapses.

## Limits

- A fact without a model here is still open. The engine gives up on size and time limits.
- "Not shown" in the finite column means that Vampire did not find a proof in its time limit (3 s, or 2 s for the facts
  still open), not that a finite model exists.
- The engine's own PROVED verdicts carry no proof object. Every such verdict counted above was confirmed by E or
  Vampire.
- One bug was found and fixed on the way: with inductive families on, an expansion could drop hypotheses and report
  a false PROVED. No MODEL verdict was affected, since those are checked separately.

## Credits and earlier work

The greedy method is not new. The ETP paper describes it (arXiv:2512.07087, Section 5, "Greedy constructions"), and
ETP already has an automated version by Daniel Weber (`Generated/Greedy/src/forcer.py`, Vampire-based, with Lean
output). New here are a fast standalone implementation, the verified checker, and the use on conjunctions. Infinite
models for single laws of order five are in arXiv:2609.05690. Whether some of these conjunctions were settled
elsewhere was not checked beyond a short search; ETP members report unpublished work on conjunctions of order ≤ 3.

## Reproducing

The C++ files need GCC (`bits/stdc++.h`), so on macOS build them in a Linux container. The scripts need Python 3 with
sympy and gmpy2 for the linear part only, and zstandard only to read the `.zst` files.

```
g++ -O2 -std=c++17 -o build/greedy_complete src/greedy_complete.cpp      # after mkdir -p build
g++ -O3 -std=c++17 -o build/nc_groebner src/nc_groebner.cpp
export ETP_EQUATIONS=/path/to/equational_theories/data/equations.txt     # default: ../vendor/equational_theories/...

python3 src/solve.py ../release/results/order3.open.tsv out.jsonl       # greedy search (GNU xargs)
python3 src/solve.py facts.tsv out.jsonl --extra 40                     # with a third law
python3 src/solve.py facts.tsv out.jsonl --extra '!abb>a=b'             # with a rule: x ◇ y = y only if x = y
python3 src/solve.py facts.tsv out.jsonl --wid 2 --img 2                # widen growing families
python3 src/verify_ext.py out.jsonl ext.jsonl && python3 src/verify_sim.py out.jsonl
python3 src/make_cert.py 73 124 2 > lean/Demo.lean                      # one Lean certificate
python3 src/certify.py out.jsonl status.jsonl 3600                      # many of them (after lake build)
python3 src/finite_class.py 3 fin.jsonl 3600 out.jsonl                  # which ones hold in every finite magma (Vampire)
python3 src/linear_primes.py facts.tsv primes.jsonl && python3 src/linear_candidates.py lin.jsonl primes.jsonl
python3 src/linear_models.py lin.jsonl models.jsonl
python3 src/translation_invariant_check.py                              # re-check the translation-invariant models (numpy)

cd lean && lake build            # framework, checker, headline theorems (about 2 minutes)
lake build Certs                 # every bulk certificate (hours)
```

| path | what |
|---|---|
| `results/refuted.tsv` | the 3,201 refuted facts: method, finite status, Lean module |
| `results/still_open.tsv` | the 4,027 facts still open, with finite status where tested |
| `results/ti_greedy_sim.tsv` | third pass: for each open pair, how many of 5 simulated orders survive, per start (evidence only) |
| `results/greedy_certificates.jsonl.zst` | rules and forced entries for every greedy model |
| `results/linear_models.jsonl`, `strongest_linear_models.jsonl.zst`, `cyclotomic_models.jsonl`, `translation_invariant_models.jsonl` | explicit finite models |
| `results/strongest_collapse.tsv.zst` | a verdict for each of the 33,340 strongest collapses |
| `results/population_sample.tsv.zst` | the random sample of 6,000 guesses |
| `results/finite_proofs.jsonl.zst` | Vampire proofs of the finite collapses and implications |
| `lean/Certs/` | one theorem `ETP.n_A_B_C : Refutes EA EB EC` per certified fact |
