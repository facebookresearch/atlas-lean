# Branch-WSTS and cover-WSTS

A branch-WSTS imposes order conditions along runs. A cover-WSTS restricts the states at which a larger state must be able to match a move. In both cases the distinguished initial state matters.

- [Branch-well-structured transition systems](branch-wsts.md)
- [Halting as coverability on pairs of natural numbers](halting-as-coverability.md)
- [Undecidability of coverability for branch-WSTS](branch-coverability.md)
- [Halting as boundedness on the natural numbers](halting-as-boundedness.md)
- [Undecidability of boundedness for branch-WSTS](branch-boundedness.md)
- [Cover monotonicity at a distinguished initial state](cover-monotonicity-at-a-distinguished-initial-state.md)
- [Undecidable coverability with a separate query start](undecidable-coverability-with-a-separate-query-start.md)

Every finitely branching [well-structured transition system](../../../../ComputerScience/concurrent-systems-and-protocols/well-structured-transition-systems/wsts.md) with strong monotony is a branch-WSTS. For ordinary well-structured transition systems with decidable order and an effective predecessor basis, [coverability is decidable](../timed-and-infinite-state-verification/coverability-is-decidable-for-well-structured.md). Computable successors alone do not suffice.

For branch-effective branch-WSTS, non-termination is decidable (Theorem 3.15), as is boundedness under strict branch-monotony and a partial order (Theorem 3.13). For ideally effective cover-WSTS with computable successors, coverability **from the distinguished initial state** is decidable (Theorem 5.9).

## Sources

- B. Bollig, A. Finkel and A. Suresh, "Branch-well-structured transition systems and extensions", *Logical Methods in Computer Science* 20(2), paper 12, 2024, doi:[10.46298/lmcs-20(2:12)2024](https://doi.org/10.46298/lmcs-20(2:12)2024); read in arXiv:2211.15913v4 ([arXiv](https://arxiv.org/abs/2211.15913v4)): Definitions 3.1, 3.5, 3.8 and 3.12 (branch-wqo, branch-monotony, branch-WSTS and branch-effectiveness), Theorems 3.13 and 3.15 (boundedness and non-termination), Proposition 3.16, Definition 2.5 (coverability from the initial state), Theorem 5.2 with its proof, Definition 5.3 (cover-monotony), Definition 5.8 ($x_0$-coverability), and Definition 5.6 (cover-WSTS) with Theorems 5.9 and 5.10.
