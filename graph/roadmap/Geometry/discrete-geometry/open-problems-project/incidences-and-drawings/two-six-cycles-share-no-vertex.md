# Two 6-cycles of a thrackleable graph share no vertex

Let $G$ be a finite simple graph that admits a [topological thrackle drawing](topological-thrackle-drawing.md), a drawing in which every two edges meet exactly once, either at a common endpoint or at a proper crossing. Then no two distinct [6-cycles](../../../../GraphTheory/paths-cycles-connectivity/cycle-covers/cycle.md) of $G$ have a common vertex.

The source proves this by excluding dumbbells. For integers $c', c'' > 2$ and $l \ge 0$, the *dumbbell* $DB(c',c'',l)$ is the simple graph of two disjoint cycles of lengths $c'$ and $c''$ joined by a path of length $l$; for $l = 0$ the two cycles share a single vertex, and for $-\min(c',c'') < l < 0$ the notation denotes the graph of two cycles of lengths $c'$ and $c''$ that share a path of length $-l$, so that $DB(c',c'',l)$ has $c' + c'' + l - 1$ vertices. None of the dumbbells $DB(6,6,l')$ with $-3 \le l' \le 0$ admits a thrackle drawing.

## Depends on

- [Topological thrackle drawing](topological-thrackle-drawing.md).
- [Cycles in a graph](../../../../GraphTheory/paths-cycles-connectivity/cycle-covers/cycle.md): the $6$-cycles and the paths the dumbbells are built from.

## Sources

- R. Fulek and J. Pach, [*Thrackles: An Improved Upper Bound*](https://doi.org/10.1007/978-3-319-73915-1_14), GD 2017 proceedings, LNCS 10692 (2018), §3, the paragraph before Proposition 2, p. 163, for the statement that in a thrackle no pair of $6$-cycles can share a vertex, which the authors attribute to their reference [4], the computational-approach paper below.
- R. Fulek and J. Pach, *A Computational Approach to Conway's Thrackle Conjecture*, [*Computational Geometry* 44 (2011), 345–355](https://doi.org/10.1016/j.comgeo.2011.02.001), read in the [authors' copy](https://archiveweb.epfl.ch/dcg.epfl.ch/wp-content/uploads/2018/10/thrckl.pdf): §1, p. 1, for the dumbbells $DB(c',c'',l)$ and their extension to $l < 0$, and §4, Lemma 6, p. 9, for the exclusion of $DB(6,6,l')$ with $-3 \le l' \le 0$, which that paper verifies computationally. The published version was not read, and its numbering was not compared with the authors' copy.
