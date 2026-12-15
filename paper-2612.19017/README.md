# The 37 theories of arXiv:2612.19017 in the census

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

Run them from the repository root, with numpy for `map_paper_to_etp.py`, `facts.py` and `verify.py`. Tools:
E 3.5.13, Vampire 5.1.0, Mace4 2009-11A. The three 0845 facts need the longer Mace4 run noted above.

The code was written with an AI coding assistant (Claude Code), directed and reviewed by Carlo Perassi.
