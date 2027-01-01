# Undecidable coverability with a separate query start

The input consists of a [cover-WSTS](cover-monotonicity-at-a-distinguished-initial-state.md) with distinguished initial state $x_0$ and two states $s$ and $t$. The system is given effectively, with programs deciding the order and listing the finite set of successors of each state. Write $\to^*$ for reachability by zero or more steps, ignoring labels.

There is no algorithm that decides on every such input whether $t$ is coverable from $s$, that is, whether

$$
\exists u\in X,\ s\to^*u\text{ and }t\le u,
$$

where $X$ is the state space. The query supplies $s$ independently of $x_0$. It need not equal $x_0$ or belong to its cover. Cover monotonicity is still required only on the cover of $x_0$.

## Depends on

- [Cover monotonicity at a distinguished initial state](cover-monotonicity-at-a-distinguished-initial-state.md)
- [Coverability from a state](../../../../ComputerScience/concurrent-systems-and-protocols/well-structured-transition-systems/can-cover.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of halting for two-counter machines started with zero counters](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Dickson's lemma for finite products](../../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/decision-procedures/dickson-s-lemma.md)

## Sources

- [B. Bollig, A. Finkel and A. Suresh, *Branch-well-structured transition systems and extensions*, Logical Methods in Computer Science 20(2), paper 12 (2024), arXiv:2211.15913v4, Theorem 5.10][bollig2024branch] (not read; unverified).

[bollig2024branch]: https://arxiv.org/abs/2211.15913v4
