# Nilpotency is undecidable for radius-one cellular automata with a spreading state

Consider a one-dimensional cellular automaton $F$ of radius $1$ on a finite alphabet $Q$, with local rule $f:Q^3\to Q$. A state $s\in Q$ is *spreading* if $f(a,b,c)=s$ whenever $s\in\{a,b,c\}$. Even for automata with such a state, it is undecidable whether $F$ is nilpotent: whether there exists a single $t>0$ for which $F^t$ is constant on $Q^{\mathbb Z}$.

## Depends on

- [Cellular automata on $\mathbb Z^d$](../cellular-automata-on-z-d.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The tiling problem for NW-deterministic tile sets is undecidable](../../../undecidable-problems/wang-tiles/the-tiling-problem-for-nw-deterministic-tile-sets.md)

## Sources

- Jarkko Kari, [“The Nilpotency Problem of One-Dimensional Cellular Automata”](https://doi.org/10.1137/0221036), *SIAM Journal on Computing* 21 (1992), 571–586. The abstract identifies the reduction from NW-deterministic tiling.
- Nicolas Ollinger and Guillaume Theyssier, [“Freezing, Bounded-Change and Convergent Cellular Automata”](https://doi.org/10.46298/dmtcs.5734), *DMTCS* 24(1) (2022), [arXiv:1908.06751v4](https://arxiv.org/abs/1908.06751v4), proof of Theorem 1, p. 9: “the nilpotency problem for 1D CA of radius 1 with a spreading state.”
