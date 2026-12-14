# Satisfiability of counting CTL with diagonal constraints is undecidable

Whether some Kripke structure satisfies a counting CTL formula is undecidable once constraints may compare two counts with coefficients ±1, even without Boolean combinations in constraints.

**Theorem (Laroussinie, Meyer and Petonnet).** The [satisfiability problem](counting-ctl.md) for CCTL$_{\pm 1}$ is undecidable: there is no algorithm that decides, given a CCTL$_{\pm 1}$ formula $\Phi$, whose constraints are single linear constraints with coefficients in $\{-1, 1\}$, whether some finite Kripke structure has a state satisfying $\Phi$ (Theorem 5.1 of the source, by a reduction from the halting problem for two-counter machines).

## Depends on

- [Counting CTL](counting-ctl.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

- [Halting of two-counter machines reduces to satisfiability of counting CTL with diagonal constraints](halting-reduces-to-counting-ctl-satisfiability.md)

## Proof depends on

- [Two-counter machines are universal](../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- F. Laroussinie, A. Meyer and E. Petonnet, "Counting CTL", *Logical Methods in Computer Science* 9(1), 2013, paper 3, <https://doi.org/10.2168/LMCS-9(1:3)2013>; numbers from arXiv:1211.4651v4, <https://arxiv.org/abs/1211.4651v4>: Theorem 5.1 and its proof; Definitions 2.1–2.3 for the model and formula conventions.
