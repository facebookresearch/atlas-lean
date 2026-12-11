# Nilpotency with a spreading state is undecidable at radius one

The input is a finite alphabet $A$, whose size may vary between instances, together with a radius-one rule table $f:A^2\to A$. It defines the one-sided cellular automaton $F:A^{\mathbb N}\to A^{\mathbb N}$ by $F(c)_i=f(c_i,c_{i+1})$. Even among rules with a spreading state, there is no algorithm deciding whether $F$ is nilpotent.

## Depends on

- [Nilpotency and spreading states on the one-sided shift](one-sided-nilpotency.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The tiling problem for NW-deterministic tile sets is undecidable](../../../undecidable-problems/wang-tiles/the-tiling-problem-for-nw-deterministic-tile-sets.md)

## Sources

- J. Jalonen and J. Kari, “On the conjugacy problem of cellular automata,” *Information and Computation* 274 (2020), 104531, [doi:10.1016/j.ic.2020.104531](https://doi.org/10.1016/j.ic.2020.104531). Numbering in [arXiv:1906.00796v1](https://arxiv.org/abs/1906.00796v1): §4.1, Theorem 1 (attributed there to J. Kari and to S. Aanderaa and H. Lewis); §3.1 for spreading states.
