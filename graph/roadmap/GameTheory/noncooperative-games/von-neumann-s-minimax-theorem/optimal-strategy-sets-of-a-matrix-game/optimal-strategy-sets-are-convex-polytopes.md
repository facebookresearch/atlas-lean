# Optimal strategy sets of a finite zero-sum game are convex polytopes

In a finite two-player zero-sum game with payoff matrix $A$ ($m \times n$, row player maximizing) and value $v$, the set of optimal (maximin) mixed strategies of the row player is $\{x \in \Delta_m : x^{\mathsf T}Ae_j \ge v \text{ for } j = 1, \dots, n\}$, the intersection of the simplex with $n$ closed half-spaces. It is therefore a convex polytope, and it is nonempty by the minimax theorem; the same holds for the column player. Any convex combination of optimal strategies is optimal.

## Depends on

- [Maximin strategy of a zero-sum matrix game](../optimal-strategies-of-a-zero-sum-matrix-game-for/is-maximin-strategy.md)
- [Minimax strategy of a zero-sum matrix game](../optimal-strategies-of-a-zero-sum-matrix-game-for/is-minimax-strategy.md)
- [Matrix Game Value](../matrix-game-value.md)
- [Convex polytope](../../../../Geometry/discrete-geometry/part-01/platonic-solids-and-regular-polytopes/convex-polytope.md)

## Proof depends on

- [Von Neumann's minimax theorem](../matrix-game-minimax.md)
- [Saddle point of a matrix game](../matrix-game-exists-is-saddle-point-on.md)
- [Maximin strategies are those guaranteeing the value](../is-maximin-strategy-iff.md)
- [Minimax strategies are those conceding at most the value](../is-minimax-strategy-iff.md)
- [The optimal strategy sets of a finite zero-sum matrix game are convex](optimal-strategy-sets-are-convex.md)
- [Weight vectors of the standard simplex](../../../../Geometry/convex-geometry/convex-spaces/the-standard-simplex/mem-range-weights-iff.md)
- [H-polyhedron](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/polyhedra-and-cones-basic-definitions/h-polyhedron.md)
- [Minkowski–Weyl decomposition theorem for polyhedra](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/minkowski-weyl-polyhedron-decomposition.md)
- [Finitely generated cone](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/polyhedra-and-cones-basic-definitions/fg-cone.md)
- [The vertex set of a polytope is finite](../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/extreme-points-finite.md)
- [The convex hull of a finite set is compact](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/convex-hulls-of-finite-sets/convex-hull-of-finite-set-is-compact.md)
- [Krein–Milman theorem](../../../../Analysis/banach-spaces/duality-and-weak-topologies/krein-milman.md)
- [Shift invariance of the maximin strategies](../is-maximin-strategy-add-const-iff.md)
- [Shift invariance of the minimax strategies](../is-minimax-strategy-add-const-iff.md)
- [Shift invariance of the value](../matrix-game-value-add-const.md)

## Sources

- D. Blackwell and M. A. Girshick, *Theory of Games and Statistical Decisions*, John Wiley & Sons, New York, 1954: §2.7, p. 65 (for a finite game, the set of good strategies of each player is the convex hull of a finite set of extreme points), Theorem 2.7.3 with its proof (pp. 67–69), and p. 69 (the hypothesis that the value is nonzero is unimportant, since adding the same constant to every entry of $A$ leaves the sets of good strategies unchanged). Read in the Digital Library of India scan at the Internet Archive, item `dli.scoerat.1931theoryofgamesandstatisticaldecisions` (PDF pages 81–85).
- M. Dresher, *Games of Strategy: Theory and Applications*, Prentice-Hall, Englewood Cliffs, N.J., 1961: Chapter 3, §10 "Determining the sets of optimal strategies", p. 49 (the convex sets $T_1$ and $T_2$ of optimal strategies are determined by their extreme points; each pair of extreme points, one of $T_1$ and one of $T_2$, comes from a nonsingular submatrix whose solution has all strategies active, and there are finitely many submatrices, so $T_1$ and $T_2$ are polyhedral sets spanned by finitely many vertices). Read in the RAND Corporation's reissue of 2007 (document CB-149-1), a scan of the 1961 edition that keeps its page numbers: <https://www.rand.org/pubs/commercial_books/CB149-1.html> (PDF page 61).
