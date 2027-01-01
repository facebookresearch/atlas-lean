# Infinite paths of acyclic path rules are undecidable

There is an algorithm that, given a finite set $T$ of [Wang tiles](../../../undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md), computes an acyclic [path rule](path-rules-on-the-square-grid.md) $\delta_T$ over a nonempty alphabet with the following properties:

1. some configuration has an infinite path if and only if $T$ admits a valid tiling of the plane;
2. if the [bound for the tile set SNAKES](disjoint-infinite-snakes-in-one-tiling.md) holds with an integer $r$, then every configuration of $\delta_T$ has at most $r$ infinite paths, for every $T$.

So no algorithm decides whether some configuration of a given path rule has an infinite path, also if the path rule is known to be acyclic. This does not use the bound. If the bound holds with $r$, the same is true for path rules that are known to be acyclic and to have at most $r$ infinite paths in every configuration.

## Depends on

- [Path rules on the square grid](path-rules-on-the-square-grid.md)
- [Wang tiles and valid tilings](../../../undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The tile set SNAKES and its plane-filling property](../../../undecidable-problems/wang-tiles/the-tile-set-snakes.md)
- [Disjoint infinite valid paths of the tile set SNAKES in one tiling](disjoint-infinite-snakes-in-one-tiling.md), a goal, assumed in item 2 only
- [Compactness criterion for Wang tilings](../../../undecidable-problems/wang-tiles/exists-valid-iff-squares.md)
- [The tiling problem is undecidable](../../../undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)

## Expansion

The path rule follows the arrows of SNAKES as long as the tilings by SNAKES and by $T$ are valid. For the empty set $T$ it has one symbol and no arrows. A source check compares the statement with Propositions 9 and 10 of the article cited below.

## Sources

- J. Jalonen and J. Kari, *On the conjugacy problem of cellular automata*, Information and Computation 274 (2020), article 104531, [doi:10.1016/j.ic.2020.104531](https://doi.org/10.1016/j.ic.2020.104531); in [arXiv:1906.00796v1](https://arxiv.org/abs/1906.00796v1), Section 5.1, pp. 14–17: background, for the undecidability for acyclic orientations, which the article takes from J. Kari, *Reversibility and surjectivity problems of cellular automata*, Journal of Computer and System Sciences 48 (1994), 149–182.

The statement in this form and its proof are derived here.
