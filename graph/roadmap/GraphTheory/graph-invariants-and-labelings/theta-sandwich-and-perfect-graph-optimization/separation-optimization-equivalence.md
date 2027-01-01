# Grotschel-Lovasz-Schrijver equivalence of separation and optimization

For every class $\mathcal{P}$ of well-described polyhedra, the strong separation problem over $\mathcal{P}$ is solvable in polynomial time if and only if the strong optimization problem over $\mathcal{P}$ is. More precisely, there is an oracle-polynomial algorithm that, given $(n, \varphi)$ and a strong separation oracle for $P$, solves the strong optimization problem over $P$ in time polynomial in $n$, $\varphi$ and the encoding length of $c$, and conversely there is an oracle-polynomial algorithm solving strong separation from a strong optimization oracle.

## Proof sketch

From separation to optimization: run the central-cut ellipsoid method on $P \cap \{x : c^\top x \ge \gamma\}$ with binary search over $\gamma$; the facet complexity bound gives a priori bounds on the size of vertices and on the volume of a slightly enlarged full-dimensional version of $P$, which bounds the number of iterations, and near-optimal points are rounded to exact optimal vertices by simultaneous Diophantine approximation, after first determining the affine hull when $P$ is not full-dimensional. From optimization to separation: for full-dimensional $P$ containing the origin in its interior the polar $P^\ast$ is again well-described, an optimization oracle over $P$ is a separation oracle for $P^\ast$, and applying the first direction to $P^\ast$ yields a facet of $P$ violated by the query point.

## Depends on

- [Well-described polyhedra, centered convex bodies and the strong and weak oracle problems](well-described-polyhedra-and-oracle-problems.md)

## Proof depends on

- [The ellipsoid method finds a point](../../../Analysis/convex-analysis-and-variations/optimization-algorithms/ellipsoid-method/ellipsoid-run-finds-point.md)
- [Volume reduction of the ellipsoid method](../../../Analysis/convex-analysis-and-variations/optimization-algorithms/ellipsoid-method/volume-ratio-lt-exp.md)
- [Polar of a set](../../../Analysis/convex-analysis-and-variations/convex-cones-polars-and-convex-topology/polar-sets/polar-set.md)
- [Vertices of standard-form polyhedra have small denominators](../../../Geometry/convex-geometry/linear-and-integer-optimization/polynomial-time-linear-programming/vertices-of-standard-form-polyhedra-have-small-denominators.md)
- [Near-optimal points round to optimal vertices](../../../Geometry/convex-geometry/linear-and-integer-optimization/polynomial-time-linear-programming/near-optimal-points-round-to-optimal-vertices.md)
- [Polarity of separation and optimization](../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/polarity-of-separation-and-optimization.md)

## Expansion

For the general oracle reductions, separate the following steps (Grötschel–Lovász–Schrijver, Chapter 6):

- **Facet–vertex complexity bounds** (GLS Lemma 6.2.4): a polyhedron of facet-complexity $\varphi$ has vertex-complexity at most $4 n^2 \varphi$, and one of vertex-complexity $\nu$ has facet-complexity at most $3 n^2 \nu$, derived via Hadamard's determinant inequality and Cramer's rule.
- **Weak-to-strong reduction via rational rounding and simultaneous Diophantine approximation** (GLS §§5.3, 6.2–6.4): using LLL basis reduction (or continued fractions) to round an $\varepsilon$-approximate feasible or optimal point returned by the ellipsoid method to an exact rational point or affine hull equation of $P$.
- **Handling non-full-dimensional polyhedra** (GLS §6.4): sliding-objective ellipsoid iterations that iteratively discover linearly independent equations satisfied by $P$ and project onto the affine hull of $P$ until full-dimensionality holds.
- **Optimization to separation via polarity** (GLS Theorem 6.4.9): after testing feasibility, translate by a feasible point. Explain how an optimization oracle for the translated polyhedron separates its polar, how to optimize over that polar by the first reduction, and how to recover a separating inequality for the original query.

The [convex-body problems](../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/separation-and-optimization-problems.md) require ball data. The [weak oracle equivalence](../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/separation-optimization-equivalence-for-convex-bodies.md) (1981, Theorem (3.1), p. 177) is for bounded, full-dimensional bodies supplied with such data. The [strong rational-polytope](../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/strong-problems-for-rational-polytopes.md) result (Theorem (3.8), p. 180) also assumes full dimension. Neither result alone covers unbounded or lower-dimensional polyhedra. The 1981 paper discusses the failure of the weak-optimization reduction without the ball data on pp. 179–180.

## Sources

- M. Grotschel, L. Lovasz, A. Schrijver, "The ellipsoid method and its consequences in combinatorial optimization", Combinatorica 1 (1981).
  Published version, pp. 169–197, <https://doi.org/10.1007/BF02579273>: Theorems (3.1) and (3.8), pp. 177 and 180.
- M. Grotschel, L. Lovasz, A. Schrijver, "Geometric Algorithms and Combinatorial Optimization", Springer (1988).
  For the full oracle result, see also the 2nd corrected edition (1993), §6.4, Theorem (6.4.9), <https://doi.org/10.1007/978-3-642-78240-4> (not read; unverified).
