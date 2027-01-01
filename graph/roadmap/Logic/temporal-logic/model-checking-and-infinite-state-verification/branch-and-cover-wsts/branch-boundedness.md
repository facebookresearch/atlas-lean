# Undecidability of boundedness for branch-WSTS

Given a [branch-effective branch-WSTS](branch-wsts.md) with initial state $x_0$, it is undecidable whether the set of reachable states

$$
\{x\in X:x_0\to^*x\}
$$

is finite. This remains undecidable when the quasi-order is a well-quasi-order on the whole state space $X$. No strict branch-monotony is assumed.

## Depends on

- [Branch-effective branch-WSTS and boundedness](branch-wsts.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting as boundedness on the natural numbers](halting-as-boundedness.md)
- [Undecidability of halting on the empty word](../../../../ComputerScience/machine-learning/transformers-and-language-models/recurrent-language-models/empty-input-halting-in-rnn-reductions.md)
- [Parametrized s-m-n theorem](../../../../TheoryOfComputation/computability/exists-computable-code.md), for the programs of the systems, computed from the table
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

The reduction from halting on the empty word has a page of its own, listed first under Proof depends on; the systems it uses are even strongly monotone. No further steps need pages.

- Source check: compare the statement and the route of its proof with Proposition 3.16 of the source, including whether it goes through reset Petri nets.

## Sources

- B. Bollig, A. Finkel and A. Suresh, "Branch-well-structured transition systems and extensions", *Logical Methods in Computer Science* 20(2), paper 12, 2024; [arXiv:2211.15913v4](https://arxiv.org/abs/2211.15913v4), Proposition 3.16.
