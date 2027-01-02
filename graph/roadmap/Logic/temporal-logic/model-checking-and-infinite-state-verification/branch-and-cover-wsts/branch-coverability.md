# Undecidability of coverability for branch-WSTS

There is no algorithm that, given a [branch-effective branch-WSTS](branch-wsts.md) with distinguished initial state $x_0$ and a target $t$, decides whether $x_0\to^*u$ for some state $u$ with $t\le u$. This holds even when the order on the entire state space is a well-quasi-order and the system is strongly monotone.

The system is part of the input, with programs computing its successors and deciding its order. The question starts at its own $x_0$, not at an independently supplied state.

## Depends on

- [Branch-WSTS, strong monotony and initial-state coverability](branch-wsts.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting as coverability on pairs of natural numbers](halting-as-coverability.md)
- [Undecidability of halting on the empty word](../../../../ComputerScience/machine-learning/transformers-and-language-models/recurrent-language-models/empty-input-halting-in-rnn-reductions.md)
- [Undecidability of halting for program-input pairs](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Sources

- B. Bollig, A. Finkel and A. Suresh, "Branch-well-structured transition systems and extensions", *Logical Methods in Computer Science* 20(2), paper 12, 2024; [arXiv:2211.15913v4](https://arxiv.org/abs/2211.15913v4), Definition 2.5 and Theorem 5.2 with its proof.
