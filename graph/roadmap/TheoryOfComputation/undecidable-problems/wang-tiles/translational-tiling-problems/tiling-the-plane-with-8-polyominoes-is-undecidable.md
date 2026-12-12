# Tiling the plane with translates of 8 polyominoes is undecidable

No algorithm decides, given a set of eight polyominoes, whether translated copies of them tile the plane. This proves
Ollinger's conjecture and improves his bound of eleven polyominoes.

**Theorem.** The $8$-polyomino tiling problem is undecidable: there is no algorithm which, given a set of $8$ polyominoes,
decides whether the plane can be tiled by translated copies of polyominoes from the set, in the sense of
[translational tilings](translational-tilings-by-finitely-many-tiles.md) (translations only, tiles matched by shape).

The number of polyominoes is fixed at $8$; their shapes, each given as a finite set of unit cells, are the input. For one
polyomino the problem is decidable, since a polyomino that tiles the plane by translations tiles it periodically (Beauquier
and Nivat). Ollinger proved undecidability for $11$ polyominoes, and the first author of the source earlier for $10$ and for
$9$ polyominoes (the case of $9$ in a manuscript in Chinese).

The source proves the theorem by reduction from Wang's domino problem, the [tiling problem](../the-tiling-problem-is-undecidable.md)
for Wang tiles, which is undecidable: from each nonempty finite set $W$ of Wang tiles it constructs the
[eight polyominoes $P(W)$](eight-polyominoes-simulating-wang-tiles.md), which
[tile the plane by translations exactly when $W$ admits a valid tiling](eight-polyominoes-tile-exactly-when-wang-tiles-do.md).

## Depends on

- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The tiling problem is undecidable](../the-tiling-problem-is-undecidable.md)
- [Eight polyominoes simulating a Wang tile set](eight-polyominoes-simulating-wang-tiles.md)
- [The eight polyominoes tile the plane exactly when the Wang tiles do](eight-polyominoes-tile-exactly-when-wang-tiles-do.md)

## Sources

- C. Yang, Z. Zhang, "Translational tiling with 8 polyominoes is undecidable", *Discrete & Computational Geometry* 75(4):1048–1059, 2026, doi:[10.1007/s00454-024-00706-1](https://doi.org/10.1007/s00454-024-00706-1). Numbering of the version read, arXiv:2403.13472v1 (titled "A proof of Ollinger's conjecture: undecidability of tiling the plane with a set of 8 polyominoes"): Theorem 3 (the main theorem), Theorem 2 (Ollinger's eleven polyominoes, restated with its citation), Problem 1, Section 1 (the earlier bound of ten polyominoes and Ollinger's conjecture), and the proof of Theorem 3 in Section 2 (the reduction from Wang's domino problem).
