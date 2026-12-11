# Consistency is undecidable for non-overlapping planar substitutions

No algorithm decides whether a given **non-overlapping** two-dimensional
combinatorial substitution is consistent. The input promise is that, along
every rule path between distinct cells of a covered pattern, their placed
base images have disjoint supports. It does not assume path independence.

## Proof

In the modified weak cycle reduction each tile carries an arrow with both
an entrance and an exit. A starting domino must match in edge color, exactly
one tile must point to the other, and the tip of that arrow must meet the
tail of the other. The rule puts the pointed tile immediately to the right
of the pointing tile. The patterns admitting an image are paths or cycles
with matching arrows; their images consist of non-overlapping cells.

## Depends on

- [Combinatorial substitutions, consistency and overlapping](combinatorial-substitutions-and-consistency.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [From a Wang tile cycle to an inconsistent substitution](weak-cycles-and-inconsistent-substitutions.md)
- [The weak cycle tiling problem is undecidable](weak-cycle-tiling-is-undecidable.md)
- [The loop criterion for consistency](loop-criterion-for-consistency.md)

## Sources

- T. Jolivet and J. Kari, [“Consistency of multidimensional combinatorial substitutions”](https://doi.org/10.1016/j.tcs.2012.03.050), *Theoretical Computer Science* 454 (2012), 178–188. [arXiv:1112.1841v2](https://arxiv.org/abs/1112.1841v2), §2.4 and §3.1, Remark 3.2, pp. 7–8 (the modified reduction).
