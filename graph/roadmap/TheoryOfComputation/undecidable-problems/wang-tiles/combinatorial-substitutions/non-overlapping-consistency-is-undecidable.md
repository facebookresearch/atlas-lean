# Consistency is undecidable for non-overlapping planar substitutions

No algorithm decides whether a given **non-overlapping** two-dimensional
combinatorial substitution is consistent. The input promise is that, along
every rule path between distinct cells of a covered pattern, their placed
base images have disjoint supports. It does not assume path independence.

## Proof

For a finite Wang tile set $T$, decorate each tile with an ordered pair of
distinct sides: an entrance and an exit. All twelve pairs are used (four
straight arrows and eight turns). The base image of each decorated tile is
a single cell of the same type at the origin. Take **every** horizontal or
vertical domino with matching edge colors in which exactly one tile points
to the other and its exit meets the other's entrance across their common
edge; take no other domino. The rule places the image of the pointed tile
one unit to the right of the image of the pointing tile. Each tile has only
one entrance and one exit:
the patterns admitting an image are paths or cycles of matching arrows, and
their images consist of non-overlapping cells.

On a weakly tiled cycle, decorate each tile with the entrance from its
predecessor and the exit toward its successor. A circuit of $k$ edges then
has image vector $(k,0)\ne(0,0)$, so the [loop criterion](loop-criterion-for-consistency.md)
gives inconsistency. Conversely, forget the entrances and retain the exit
arrows. Each allowed step is still a rule step of the
[four-arrow substitution](weak-cycles-and-inconsistent-substitutions.md),
with the same displacement in either direction. A loop witnessing
inconsistency therefore retains its nonzero image vector, and the four-arrow
reduction gives a weakly tiled cycle for $T$.

## Depends on

- [Combinatorial substitutions, consistency and overlapping](combinatorial-substitutions-and-consistency.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [From a Wang tile cycle to an inconsistent substitution](weak-cycles-and-inconsistent-substitutions.md)
- [The weak cycle tiling problem is undecidable](weak-cycle-tiling-is-undecidable.md)
- [The loop criterion for consistency](loop-criterion-for-consistency.md)

## Sources

- T. Jolivet and J. Kari, [“Consistency of multidimensional combinatorial substitutions”](https://doi.org/10.1016/j.tcs.2012.03.050), *Theoretical Computer Science* 454 (2012), 178–188. [arXiv:1112.1841v2](https://arxiv.org/abs/1112.1841v2), §2.4 and §3.1, Remark 3.2, pp. 7–8 (the modified reduction).
