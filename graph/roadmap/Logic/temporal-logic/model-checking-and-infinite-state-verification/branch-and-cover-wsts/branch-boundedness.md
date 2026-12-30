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

- [Dickson's lemma for finite products](../../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/decision-procedures/dickson-s-lemma.md)

## Expansion

- Reset Petri nets as effective WSTS with general monotony and as branch-effective branch-WSTS under the componentwise order on markings.
- Undecidability of boundedness for reset Petri nets (Dufourd, Finkel and Schnoebelen).

## Sources

- B. Bollig, A. Finkel and A. Suresh, "Branch-well-structured transition systems and extensions", *Logical Methods in Computer Science* 20(2), paper 12, 2024; [arXiv:2211.15913v4](https://arxiv.org/abs/2211.15913v4), Proposition 3.16.
