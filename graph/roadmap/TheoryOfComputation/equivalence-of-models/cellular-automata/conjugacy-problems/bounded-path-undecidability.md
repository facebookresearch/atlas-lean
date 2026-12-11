# Infinite paths remain undecidable with bounded disjoint multiplicity

For an acyclic orientation $(\mathcal A,\delta)$ on a finite-alphabet full shift $A^{\mathbb Z^2}$, let $I(c)$ be the maximal number of pairwise disjoint infinite valid paths in $c$, and put

$$
I(\mathcal A,\delta)=\sup_{c\in A^{\mathbb Z^2}} I(c).
$$

Given such an orientation with $I(\mathcal A,\delta)<\infty$, it is undecidable whether $I(\mathcal A,\delta)=0$.

## Depends on

- [Valid paths in a lattice orientation](valid-paths.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of an infinite valid path](infinite-valid-path.md)
- [Disjoint infinite paths in the tiling reduction](bounded-path-construction.md)

## Sources

- J. Jalonen and J. Kari, “On the conjugacy problem of cellular automata,” *Information and Computation* 274 (2020), 104531, [doi:10.1016/j.ic.2020.104531](https://doi.org/10.1016/j.ic.2020.104531). Numbering in [arXiv:1906.00796v1](https://arxiv.org/abs/1906.00796v1): §5.1, definition of $I$ and Proposition 10.
