# Consistency is undecidable for domino-to-domino substitutions

No algorithm decides consistency even when its input is a two-dimensional
domino-to-domino substitution. In this class every concatenation rule has a
horizontal or vertical unit offset both in its input and in its output, and
the base image of each type occurring in the rule is a single cell at the
origin.

## Proof

The substitution built from a finite Wang tile set by decorating tiles with
four arrows is already domino-to-domino. A decision for consistency on this
class would decide weak cycle tiling, with the yes and no answers exchanged.

## Depends on

- [Combinatorial substitutions, consistency and overlapping](combinatorial-substitutions-and-consistency.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [From a Wang tile cycle to an inconsistent substitution](weak-cycles-and-inconsistent-substitutions.md)
- [The weak cycle tiling problem is undecidable](weak-cycle-tiling-is-undecidable.md)

## Sources

- T. Jolivet and J. Kari, [“Consistency of multidimensional combinatorial substitutions”](https://doi.org/10.1016/j.tcs.2012.03.050), *Theoretical Computer Science* 454 (2012), 178–188. [arXiv:1112.1841v2](https://arxiv.org/abs/1112.1841v2), §2.2 (domino-to-domino substitutions) and §3.1, proof of Theorem 3.1 and first paragraph of Remark 3.2.
