# Undecidability of avoiding letters in triangular tables

There is no algorithm that decides, given a [triangular rule](triangular-tables-with-a-left-marker-and-right-blanks.md), whether its table avoids its forbidden letters.

More precisely, number the letters from $0$ to $s-1$ for an arbitrary $s\ge 1$, and use $s$ for the external left marker. Encode the rule by $s$, the start and blank indices, the $s$ membership bits of the forbidden set, and the outputs of the local function in lexicographic order of the input triples. Use a primitive recursive coding of finite lists of natural numbers with primitive recursive decoding. No [multi-stack Turing machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) decides avoidance on all valid codes. No answer is prescribed on invalid codes.

## Depends on

- [Triangular tables with a left marker and right blanks](triangular-tables-with-a-left-marker-and-right-blanks.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [Deterministic local one-tape machines](../../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/polynomial-time-on-single-tape-machines/machine.md)
- [Step with a left endpoint](../../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/polynomial-time-on-single-tape-machines/reading-a-turing-machine-step-in-a-three-cell-wi/left-bounded-step.md)
- [Radius one on the half-line](../../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/polynomial-time-on-single-tape-machines/reading-a-turing-machine-step-in-a-three-cell-wi/marked-cell-left-bounded-step.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Decidability by multi-stack machines is closed under complement](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)

## Expansion

Separate the compilation of a fixed two-sided machine and a varying word into a blank-tape machine with a left endpoint from the correspondence between its marked configurations and successive triangular rows.

## Sources

- ATLAS, [Three-cell update](../../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/polynomial-time-on-single-tape-machines/reading-a-turing-machine-step-in-a-three-cell-wi/local-step.md), for the local form of a Turing step.

The undecidability result is derived here.
