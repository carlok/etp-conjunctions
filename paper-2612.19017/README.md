# The theories of arXiv:2612.19017 in the census

S. Reguyal and N. D. Goodman, *Mathematica Incognita: Characterizing Open-Ended Mathematical Exploration in
Language Models*, arXiv:2612.19017v2, build a benchmark from two-axiom theories over one binary operation. Each axiom
has at most two operations per side, so each is an ETP law of order ≤ 4. This folder looks up the 37 theories of the
paper's theory table (appendix A.7) in the census and settles every guess the census makes for them.

No claim of novelty. The paper's authors had no part in this folder.

## What the table is

For each theory, written as ETP laws A1 ∧ A2:

- **guesses**: the strongest emergent laws C from the census. These are ETP laws of order ≤ 4 that hold on every
  magma of order ≤ 4 (and on ETP's 564 larger magmas) satisfying A1 and A2, minus what A1 or A2 implies alone in
  ETP's graph.
- **proved**: E 3.5.13 (`--auto`, 10 s CPU) proves A1 ∧ A2 ⊨ C. The axioms are the paper's own laws, not the
  class representatives.
- **refuted**: Mace4 finds a finite model of A1 ∧ A2 in which C fails.

Every C is emergent: ETP's graph shows that neither A1 nor A2 alone implies it, and that A1 and A2 are incomparable.
So each proved C is a law that needs both axioms. In the paper's terms, that is one "follows" question and two
axiom-ablation "does not follow" questions.

## Result

561 guesses over 34 theories: **472 proved, 89 refuted, 0 open.** Theories 1147, 0915 and 0412 have no guess.

- Before this run, the census had 157 of the 561 proved (through equivalent base facts) and 1 refuted. The rest were
  untried. All 157 were proved again directly.
- The countermodels have 5, 6 or 8 elements. Three facts of theory 0845 needed Mace4 at sizes 2–12 for 150 s (each
  gave an 8-element model); Vampire found no proof of them in 120 s.
- Theory 0038: the census guessed associativity (E4512). A 5-element model refutes it, as the paper's
  non-associativity filter requires (`results/theory0038_nonassoc.*`).

Per theory: [`results/theories37_summary.table.md`](results/theories37_summary.table.md). Per fact:
[`results/theories37_facts.tsv`](results/theories37_facts.tsv), with the law, status, method, model size and the
model as a row-major table (entry (a,b) = a ◇ b).

## All 373 selected theories

The paper's filters (A.5) keep 373 of 1,953 pairs. The list comes from the `selected` field of
`data/future-utility/selection/bounded-rewrites-size11-selected-20260921.json` in the paper's repository
(https://github.com/sreguyal/mathematica-incognita), and `selected_from_repo.py` turns it into table rows. All 373
map to pairs of ETP laws, and the 37 theories of A.7 are among them.

The same method was used: the 561 facts of the 37 theories are reused, and the other 6,336 ran with the same
settings.

- **6,897 guesses over 350 theories: 6,225 proved, 672 refuted, 0 open.** 23 theories have no guess.
- 325 of the 350 have at least one proved emergent law; in the other 25 every guess is refuted.
- Countermodels have 5–10 elements: 327 have 5, 220 have 6, 13 have 7, 93 have 8, 3 have 9 and 1 has 10.
- 15 facts needed Mace4 at sizes 2–12 for 150 s, and each gave an 8-element model. They belong to theories 0096,
  0215, 0240, 0273, 0750 and 1223. Except for 0240, these share axiom E4679 with 0845.
- Checks as below: 672 models, 1,105 combinations of a proved fact with a model of the same theory, and 0 problems.
  Vampire re-proved a second random sample of 40 proofs, 40 of 40.

Files: `results-373/` (`theories373_summary.table.md`, `theories373_facts.tsv`, `results_final.jsonl`,
`paper_etp_map_373.tsv`, `vamp40.txt`).

## The two-operation pilot (A.14)

`pilot/` holds two independent things.

**The theory through duet** (https://github.com/carlok/duet, commit 4320d1c). The scripts run inside duet's
container with its data mounted read-only and an in-memory corpus, so they write nothing to duet's data:
`podman run --rm -v "$PWD/work:/data:ro" -v "$PWD/soup:/app/soup:ro" -v "<pilot>:/out" soup python3 /out/pilot.py`
(and `pilot2.py`). ⋆ is written ·, and ◇ is written ∘.

- On duet's 12,509 probes there are 48 models, and 87 laws of order ≤ 4 hold in all of them but in no
  single-axiom theory. That is level 0, and it overstates.
- Duet's verifier finds 18 more models, on 2–5 elements. On the resulting 66 models, only one law of order ≤ 4
  needs more than one axiom: (x⋆x)⋆x = (x◇x)⋆x. E proves it (9 steps), and its only minimal core is {A1, A3}. By
  hand: y = x in A1 and in A3 makes both sides equal x◇(x⋆x).
- Under duet's last verifier config (V8: off-diagonal claims only), the theory gets no claim, because that law has
  one variable.

**The 30 exam questions, solved from the printed statements** (`exam.py`: E 30 s, then Mace4 from size 2 up, so
the first model found is the smallest; Vampire 60 s as a fallback, never needed).

- 15 follow and 15 do not.
- The smallest countermodels have 3 elements for 7 questions, 4 for 6, and 5 for 2, which is what A.14 states.
- `exam_check.py` re-evaluates the 15 models with its own parser, with the defined operations expanded:
  assumptions hold and the goal fails in all 15.
- The paper does not print its answer key, so this checks the stated counts only. The per-question answers are
  in `exam_results.json`, and the models are in `exam-models/` (Mace4 output, user and host replaced).

## Checks

- `verify.py` has its own parser and evaluator, shares no code with `attack.py`, and checks three things:
  - each of the 89 models satisfies A1 and A2 and violates C;
  - none of the 129 (proved fact, model of the same theory) combinations contradicts a proof;
  - every C is emergent and every A1, A2 incomparable in ETP's graph.

  0 problems.
- Vampire 5.1.0 (20 s) re-proved a random 40 of E's 472 proofs: 40 Theorem (`results/vamp40.txt`).
- E's proof objects were not kept, and there are no Lean certificates.

## Caveats

- Only strongest guesses were attacked. If a strongest guess is refuted, a weaker emergent law may still hold. So
  "all guesses refuted" (0038, 0775, 1248) does not mean the theory has no emergent law of order ≤ 4.
- An emergent law that fails on some magma of order ≤ 4 is not implied, so it cannot be missing from the list.

## Files

| file | what |
|---|---|
| `map_paper_to_etp.py` | parses the paper's theory table, matches each axiom to an ETP law up to renaming and side swap, and looks each pair up in ETP's graph and the census → `results/paper_etp_map.tsv` |
| `facts.py` | lists the census's strongest guesses for the theories, with the paper's own laws as A1, A2 |
| `attack.py` | E 10 s, then Mace4 sizes 2–10 for 20 s, on 8 threads → `results.jsonl` |
| `verify.py` | the independent checks above |
| `table.py` | builds the two table files |
| `results/results_final.jsonl` | raw results, models included; the three 0845 facts carry the longer Mace4 run |
| `selected_from_repo.py` | turns the paper repository's 373 selected theories into table rows for `map_paper_to_etp.py` |
| `results-373/` | the same tables for all 373; `results_final.jsonl` holds all 6,897 facts, and the 15 facts that needed the longer Mace4 run say so in `note` |
| `pilot/` | the A.14 pilot: `pilot.py` and `pilot2.py` (duet), `exam.py` and `exam_check.py` (the 30 questions), JSON results, `exam-models/` |

## Reproducing

Set up `vendor/equational_theories`, `data/classes.json` and `data/class_imp.npy` as in the top-level README and
`LOG.md`. The paper's table is in `sections/appendix_theories.tex` of the arXiv source of 2612.19017v2. It is not
included here.

```
python3 -I paper-2612.19017/map_paper_to_etp.py <arXiv source>/sections/appendix_theories.tex . > map.tsv
python3 -I paper-2612.19017/facts.py map.tsv . facts.tsv
python3 -I paper-2612.19017/attack.py facts.tsv vendor/equational_theories/data/equations.txt work 8   # ~10 min
python3 -I paper-2612.19017/verify.py work/results.jsonl vendor/equational_theories/data/equations.txt data/classes.json data/class_imp.npy
python3 -I paper-2612.19017/table.py work/results.jsonl map.tsv vendor/equational_theories/data/equations.txt <out>
```

For the 373: `python3 -I paper-2612.19017/selected_from_repo.py <paper repo>/data/future-utility/selection/bounded-rewrites-size11-selected-20260921.json > selected373.tex`, then the same five steps on `selected373.tex` (about 15 min on 10 threads). Facts still open after `attack.py` were rerun with Mace4 sizes 2–12 for 150 s and Vampire 120 s.

For the exam: `python3 -I paper-2612.19017/pilot/exam.py <arXiv source>/sections/appendix_two_operation_exam.tex <workdir>`, then `exam_check.py` with the same arguments.

Run them from the repository root, with numpy for `map_paper_to_etp.py`, `facts.py` and `verify.py`. Tools:
E 3.5.13, Vampire 5.1.0, Mace4 2009-11A. The three 0845 facts need the longer Mace4 run noted above.

The code was written with an AI coding assistant (Claude Code), directed and reviewed by Carlo Perassi.
