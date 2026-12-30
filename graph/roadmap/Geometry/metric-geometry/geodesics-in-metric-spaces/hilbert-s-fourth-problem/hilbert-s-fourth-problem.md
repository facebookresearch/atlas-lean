# Hilbert's fourth problem

Hilbert's fourth problem, "Problem of the straight line as the shortest distance between two points", asks for the construction and systematic treatment of the geometries in which straight lines are the shortest paths. Hilbert describes them by axioms: all the axioms of Euclidean geometry are kept except the axiom on the congruence of triangles, and the statement that in every triangle the sum of two sides is greater than the third is taken as a new axiom. The problem is a programme and has no single statement.

**Hilbert's two examples.** The first is Minkowski's geometry: $\mathbb{R}^n$ with the distance $\|x - y\|$ of a norm. Its segments are shortest paths; see [straight lines are geodesics](../local-and-closed-geodesics/is-geodesic-line-map.md) and [normed spaces are geodesic](../is-geodesic-space-of-normed-space.md). They are the only shortest paths, as Hilbert's axiom on the sides of a triangle requires, when the unit ball of the norm is strictly convex. The parallel axiom holds in it. The second, in which the parallel axiom fails, is the geometry Hilbert had found in 1895 on the interior $\Omega$ of a bounded convex set: for distinct points $x, y \in \Omega$ let the line through them meet the boundary of $\Omega$ in $a$ and $b$, in the order $a, x, y, b$, and put

$$d(x, y) = \log \frac{|y - a| \, |x - b|}{|x - a| \, |y - b|} .$$

When $\Omega$ is a disc or an ellipsoid this is, up to a factor, the Klein model of hyperbolic geometry. On an open simplex it is given by the formula of the [Hilbert projective metric](../../../../Biology/population-dynamics/structured-population-models-and-demography/matrix-population-models/hilbert-metric.md) between positive vectors.

**The standard modern reading.** After Hamel and Busemann, the problem is to describe all metrics on open subsets of real projective space for which the projective lines are the geodesics. In Busemann's terms, a *Desarguesian space* is a nonempty open subset $R$ of the projective space $\mathbb{P}^n$ with a metric $\rho$ that induces the topology of $R$, such that closed balls are compact, any two points are joined by a curve of length equal to their distance, and $\rho(x, z) < \rho(x, y) + \rho(y, z)$ whenever $x, y, z$ are not collinear. The problem is then to find all Desarguesian spaces.

**What is known.**

- *Hamel (1903) and Busemann.* A space of this kind is of one of two types. Either there is a homeomorphism of $R$ onto $\mathbb{P}^n$ that takes the maximal geodesics to the projective lines, and these geodesics are closed and all have the same length; or there is a homeomorphism of $R$ onto an open convex subset of the affine space $\mathbb{A}^n$ that takes the maximal geodesics, which have infinite length, to the intersections of that set with the affine lines. Hamel proved this for smooth metrics, by variational methods; Busemann proved it in general, by metric methods.
- *Beltrami's theorem.* A Riemannian metric on a connected open subset of the projective plane whose geodesics lie on projective lines has constant Gauss curvature. So among Riemannian metrics the problem has only the solutions of constant curvature, and the other solutions, such as the two examples above when the unit ball of the norm or the convex set is not an ellipsoid, are [Finsler metrics](../../../differential-geometry/differentiable-manifolds/finsler-metrics/finsler-metric.md) or less regular.
- *Busemann's construction (1966).* Let $m$ be a nonnegative measure of finite total mass on the set of hyperplanes of $\mathbb{P}^n$ such that the hyperplanes through a point form a null set. Two distinct points divide the line through them into two arcs; let $\rho(x, y)$ be the smaller of the measures of the sets of hyperplanes that meet the two arcs. For measures that satisfy a positivity condition, $\rho$ is a Desarguesian metric on $\mathbb{P}^n$.
- *Pogorelov.* Every Desarguesian metric is given by Busemann's construction, in the following sense. In dimension $2$ this holds for every continuous metric. In dimension $3$ it holds for sufficiently smooth metrics, with a measure that may take negative values but is positive on the set of planes meeting any segment, and every solution is a limit, uniformly on compact sets, of smooth ones.
- *Later proofs.* Ambartzumian and Alexander proved the two-dimensional statement by other methods, without smoothness. Szabó gave proofs in every dimension for Finsler metrics of class $C^{n+2}$.

## Depends on

- [Straight lines are geodesics](../local-and-closed-geodesics/is-geodesic-line-map.md)
- [Normed spaces are geodesic](../is-geodesic-space-of-normed-space.md)
- [Hilbert Metric](../../../../Biology/population-dynamics/structured-population-models-and-demography/matrix-population-models/hilbert-metric.md)
- [Finsler metric](../../../differential-geometry/differentiable-manifolds/finsler-metrics/finsler-metric.md)

## Sources

- D. Hilbert, *Mathematical problems* (Paris, 1900), translated by M. W. Newson, Bull. Amer. Math. Soc. 8 (1902), 437–479, Problem 4, pp. 449–451. <https://doi.org/10.1090/S0002-9904-1902-00923-3>
- D. Hilbert, *Ueber die gerade Linie als kürzeste Verbindung zweier Punkte*, Math. Ann. 46 (1895), 91–96.
- G. Hamel, *Über die Geometrieen, in denen die Geraden die Kürzesten sind*, Math. Ann. 57 (1903), 231–264.
- H. Busemann, *Problem IV: Desarguesian spaces*, in *Mathematical Developments Arising from Hilbert Problems*, Proc. Sympos. Pure Math. 28, Amer. Math. Soc., 1976, pp. 131–141.
- A. V. Pogorelov, *Hilbert's Fourth Problem*, translated by R. A. Silverman, V. H. Winston & Sons, Washington, D.C., 1979, for the solution in dimensions $2$ and $3$, and *A complete solution of Hilbert's fourth problem*, Soviet Math. Dokl. 14 (1973), 46–49, the note that announced it; his results are given here as Section 5 of Papadopoulos's survey reports them.
- R. V. Ambartzumian, *A note on pseudo-metrics on the plane*, Z. Wahrscheinlichkeitstheorie verw. Gebiete 37 (1976), 145–155, and R. Alexander, *Planes for which the lines are the shortest paths between points*, Illinois J. Math. 22 (1978), 177–190, for the later proofs in dimension $2$.
- Z. I. Szabó, *Hilbert's fourth problem, I*, Adv. Math. 59 (1986), 185–301.
- A. Papadopoulos, *Hilbert's fourth problem*, in *Handbook of Hilbert Geometry*, IRMA Lectures in Mathematics and Theoretical Physics 22, European Mathematical Society, 2014, pp. 391–431: Theorem 2.2 (Beltrami), Theorem 4.1 (Hamel), Definition 5.2 (Desarguesian spaces), Section 5 (Busemann's construction and the account of Pogorelov's solution) and Section 6 (the account of the proofs of Ambartzumian, Alexander and Szabó); numbering read in arXiv:1312.3172v1, which prints the inequality of Definition 5.2 (4) reversed.
