# The limit value and freezing time problems

For a convergent cellular automaton, the limit value problem asks for the eventual state of the origin from a computable configuration, and the freezing time problem asks when the origin stops changing.

**Definition.** Let $F$ be a [convergent](convergent-cellular-automata.md) cellular automaton on $Q^{\mathbb Z^d}$, with limit configurations $F^\omega(c)$ and freezing times $\tau(c,z)$. A configuration $c\in Q^{\mathbb Z^d}$ is *computable* when the map $z\mapsto c_z$ is computable, and it is given by a Turing machine computing that map.

- The *limit value problem* $\mathrm{LIMIT}_F$ has as input a computable configuration $c$, given by a Turing machine, and as output $F^\omega(c)_0$, the state of the origin in the limit configuration.
- The *freezing time problem* $\mathrm{TIME}_F$ has the same input and as output $\tau(c,0)$, the least $t\in\mathbb N$ such that $F^{t+t'}(c)_0=F^t(c)_0$ for all $t'\ge0$.

## Depends on

- [Convergent cellular automata](convergent-cellular-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- Nicolas Ollinger and Guillaume Theyssier, [“Freezing, Bounded-Change and Convergent Cellular Automata”](https://doi.org/10.46298/dmtcs.5734), *DMTCS* 24(1) (2022), [arXiv:1908.06751v4](https://arxiv.org/abs/1908.06751v4), Definition 7, Section 5, pp. 24–25.
