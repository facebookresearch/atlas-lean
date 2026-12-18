# Bounded change is undecidable even for convergent cellular automata

Fix a dimension $d\ge 1$. Given the finite description of a cellular automaton $F$ on $\mathbb Z^d$, promised to be convergent, it is undecidable whether $F$ is bounded-change. Convergence requires every orbit to converge; bounded change requires a single $k\in\mathbb N$ bounding the number of state changes at every cell in every orbit.

In the one-dimensional reduction, the input has radius $1$ and a spreading state $s$. The output $F_2$ is the shrinking-zone simulator modified to produce its spreading error state whenever a state in the cell's neighborhood contains $s$ in either simulation data component. The output is convergent in both cases. For a nilpotent input the number of changes is uniformly bounded; for a non-nilpotent input an orbit avoiding $s$ gives simulations in which the origin changes arbitrarily many times.

## Depends on

- [Cellular automata on $\mathbb Z^d$](../cellular-automata-on-z-d.md)
- [Convergent cellular automata](convergent-cellular-automata.md)
- [Bounded-change cellular automata](bounded-change-cellular-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Nilpotency is undecidable for radius-one cellular automata with a spreading state](nilpotency-with-a-spreading-state.md)
- [Nilpotency and the occurrence of a spreading state](nilpotency-and-occurrence-of-a-spreading-state.md)
- [The shrinking-zone simulation](shrinking-zone-simulation.md)

## Sources

- Nicolas Ollinger and Guillaume Theyssier, [“Freezing, Bounded-Change and Convergent Cellular Automata”](https://doi.org/10.46298/dmtcs.5734), *DMTCS* 24(1) (2022), [arXiv:1908.06751v4](https://arxiv.org/abs/1908.06751v4), Theorem 1, second item, and its proof (construction of $F_2$), pp. 9–10.
