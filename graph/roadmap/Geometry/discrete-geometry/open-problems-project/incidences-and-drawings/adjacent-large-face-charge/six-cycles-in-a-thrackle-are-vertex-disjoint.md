# Distinct six-cycles in a thrackle are vertex-disjoint

Let $G$ be a finite simple graph that admits a topological thrackle drawing in the plane. If $C_1$ and $C_2$ are distinct cycle subgraphs of $G$, each with $6$ edges, then they have no common vertex. Changing the starting vertex or direction of traversal of a single cycle does not give a distinct cycle subgraph.

## Depends on

- [Topological thrackle drawing](../topological-thrackle-drawing.md).
- [Cycles in a graph](../../../../../GraphTheory/paths-cycles-connectivity/cycle-covers/cycle.md).

## Proof depends on

- [The four six-cycle dumbbells with a common path are not thrackleable](thrackles-exclude-six-cycle-dumbbells.md): the cited exclusion covers the case where the intersection is exactly one path of length at most $3$, including a single vertex.

## Expansion

Derived here, not stated by the cited sources: spell out the reduction from arbitrary intersections of two distinct $6$-cycles to the forbidden subgraphs. Do not assume that their intersection is connected, and distinguish the case of one common path longer than $3$ from the cases covered directly by the dumbbell lemma.

## Sources

- R. Fulek and J. Pach, [*Thrackles: An Improved Upper Bound*](https://doi.org/10.1007/978-3-319-73915-1_14), GD 2017 proceedings, LNCS 10692 (2018), §3, p. 163. The paragraph before Proposition 2 states the no-common-vertex result and cites reference [4], the 2011 journal article.
