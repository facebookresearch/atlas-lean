# The domino problem is undecidable on the octant

No algorithm decides whether a finite tileset tiles the octant of the grid.

The *octant* is the set $\{(n, m) \in \mathbb{N}^2 : m < n\}$ with the adjacency inherited from the grid, each point
joined to its horizontal and vertical neighbors inside the octant. An instance of its domino problem is a finite set
$B$ of colors with horizontal and vertical matching relations on $B$, and a solution is a coloring of the octant
whose adjacent points match, as for the [domino problem on Schreier graphs](domino-problem-on-schreier-graphs.md).

**Theorem.** There is no algorithm that, given such an instance, halts and says whether the octant can be colored.
The result goes back to Wang and is used as a classical fact in the source below; the same source's
[quadrant](../quadrant-tiling/quadrant-tiling-is-undecidable.md) and plane statements are separate.

## Depends on

- [Wang tiles and valid tilings](../wang-tiles-and-valid-tilings.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The tiling problem is undecidable](../the-tiling-problem-is-undecidable.md)

## Sources

- L. Bartholdi, "Monadic second-order logic and the domino problem on self-similar graphs", *Groups, Geometry, and Dynamics* 16(4):1423–1459, 2022, doi:[10.4171/GGD/689](https://doi.org/10.4171/GGD/689); read in [arXiv:2011.02735v1](https://arxiv.org/abs/2011.02735v1): the proof of Theorem B in Section 5.1, which invokes undecidability of the domino problem on the octant as classical and credits it to the reference below.
- Hao Wang, "Proving Theorems by Pattern Recognition – II", *Bell System Technical Journal* 40(1):1–41, 1961, doi:[10.1002/j.1538-7305.1961.tb03975.x](https://doi.org/10.1002/j.1538-7305.1961.tb03975.x) (credited by the source above; not read here).
