# Distinct six-cycles in a thrackle are vertex-disjoint

Let $G$ be a finite simple graph that admits a topological thrackle drawing in the plane. If $C_1$ and $C_2$ are distinct cycle subgraphs of $G$, each with $6$ edges, then they have no common vertex. Changing the starting vertex or direction of traversal of a single cycle does not give a distinct cycle subgraph.

## Depends on

- [Topological thrackle drawing](../topological-thrackle-drawing.md).
- [Cycles in a graph](../../../../../GraphTheory/paths-cycles-connectivity/cycles-cycle-lengths-and-cycle-covers/cycle-covers/cycle.md).

## Proof depends on

- [The four six-cycle dumbbells with a common path are not thrackleable](thrackles-exclude-six-cycle-dumbbells.md): the cited exclusion covers the case where the intersection is exactly one path of length at most $3$, including a single vertex.

## Expansion

Record the exclusion of a $4$-cycle (Lovász, Pach and Szegedy, Lemma 2.1(i)).

Derived here, not stated by the cited sources: for two distinct $6$-cycles whose intersection is a single path, the dumbbell exclusion covers lengths $0$ through $3$. A common path of length $4$ leaves two internally disjoint paths of length $2$ forming a $4$-cycle; length $5$ would require parallel edges. Thus the dumbbell and $4$-cycle exclusions, together with simplicity, cover all single-path intersections. The editions cited below (GD 2010, Lemma 4, p. 235, and the authors' copy, Lemma 6, p. 9) give no argument for intersections with two or more components. That case still needs a settling source or a checked proof.

## Sources

- R. Fulek and J. Pach, [*Thrackles: An Improved Upper Bound*](https://doi.org/10.1007/978-3-319-73915-1_14), GD 2017 proceedings, LNCS 10692 (2018), §3, p. 163. The paragraph before Proposition 2 states the no-common-vertex result and cites reference [4], the 2011 journal article.
- R. Fulek and J. Pach, [*A Computational Approach to Conway's Thrackle Conjecture*](https://doi.org/10.1007/978-3-642-18469-7_21), GD 2010 proceedings, LNCS 6502 (2011), §4, Lemma 4, p. 235; [pre-publication authors' copy of the journal article](https://archiveweb.epfl.ch/dcg.epfl.ch/wp-content/uploads/2018/10/thrckl.pdf), §4, Lemma 6, p. 9.
- L. Lovász, J. Pach and M. Szegedy, [*On Conway's Thrackle Conjecture*](https://doi.org/10.1007/PL00009322), *Discrete & Computational Geometry* 18 (1997), §2, Lemma 2.1(i), p. 371.
