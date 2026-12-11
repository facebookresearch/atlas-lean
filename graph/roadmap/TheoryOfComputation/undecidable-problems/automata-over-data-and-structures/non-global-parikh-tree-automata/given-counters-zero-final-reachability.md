# Reaching a final state with zero counters from given counter values is undecidable

There is no algorithm that, given a [two-counter machine](two-counter-machine-acceptance.md) $M=(Q,q_0,F,T)$ and two initial counter values $k_1,k_2\in\mathbb N$, decides whether $(q_0,k_1,k_2)\Rightarrow_M^*(f,0,0)$ for some $f\in F$. Here reachability is by a finite sequence of enabled increments, positive decrements and zero tests; both the machine and the initial values are inputs.

## Depends on

- [Two-counter machines and their finite computations](two-counter-machine-acceptance.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Universality of two-counter machines](../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Expansion

Herrmann and Osterholzer invoke this form of Minsky's result before Lemma 9. An expansion should connect the universal machine's halting convention to the specified final-state and zero-counter condition in this transition model. The condition concerns the contents of both counters, not only the control state.

## Sources

- L. Herrmann and J. Osterholzer, [“Non-Global Parikh Tree Automata”](https://doi.org/10.4204/EPTCS.407.8), *EPTCS* 407 (NCMA 2024), §6, p. 113, the classical reachability result cited immediately before Lemma 9. They credit M. L. Minsky, *Computation: Finite and Infinite Machines*, Prentice-Hall, 1967, their reference [17].
