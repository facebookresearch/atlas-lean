# Moussong's theorem: the Davis complex is CAT(0)

For every Coxeter system $(W, S)$ with $S$ finite, the Davis complex $\Sigma(W, S)$ equipped with its Moussong piecewise Euclidean metric is a complete, proper, finite-dimensional, contractible $\mathrm{CAT}(0)$ space.

**Theorem (Moussong; Davis, Theorem 12.3.3, with Theorem 12.2.1(i) for the right-angled case).** Let $(W, S)$ be a Coxeter system with $S$ finite, and equip the Davis complex $\Sigma(W, S)$ with the Moussong piecewise Euclidean metric of [Davis complex of a Coxeter system](davis-complex-of-a-coxeter-system.md), obtained by gluing its Euclidean Coxeter cells along their faces. Then $\Sigma(W, S)$ is a complete, proper, finite-dimensional $\mathrm{CAT}(0)$ metric space; in particular it is contractible. When $(W, S)$ is right-angled ($m_{st} \in \{2, \infty\}$ for all $s \ne t$), every Coxeter cell is a Euclidean unit cube, so $\Sigma(W, S)$ is a $\mathrm{CAT}(0)$ cube complex.

## Expansion

A good expansion links pages for:

- The vertex links of $\Sigma(W, S)$ (Davis, Lemma 12.3.1): every vertex link $\operatorname{Lk}(v, \Sigma(W, S))$ is a finite piecewise spherical simplicial complex with all edge lengths $\ge \pi/2$ that satisfies the metric flag condition: every set of vertices pairwise joined by edges whose matrix of edge-length cosines is positive definite spans a simplex.
- Moussong's lemma (Davis, Lemma I.7.4): a finite piecewise spherical simplicial complex with all edge lengths $\ge \pi/2$ is $\mathrm{CAT}(1)$ if and only if it satisfies the metric flag condition. So every vertex link of $\Sigma(W, S)$ is $\mathrm{CAT}(1)$ (Davis, Corollary 12.3.2).
- A connected piecewise Euclidean complex with finitely many isometry types of cells is a complete geodesic space (Davis, Proposition I.3.4).
- The link condition: a piecewise Euclidean complex with finitely many isometry types of cells is locally $\mathrm{CAT}(0)$ if and only if the link of each of its vertices is $\mathrm{CAT}(1)$ (Davis, Theorem I.3.5).
- $\Sigma(W, S)$ is locally finite, since its vertex links are isomorphic to the finite nerve $L(W, S)$ (Davis, Proposition 7.3.4), and has finitely many isometry types of Coxeter cells.
- $\Sigma(W, S)$ is simply connected (Davis, Lemma 7.3.5).

With the Cartan–Hadamard theorem, and the properness of complete, locally compact geodesic spaces, these results give the statement.

## Depends on

- [Davis complex of a Coxeter system](davis-complex-of-a-coxeter-system.md)
- [CAT(0) space](../../../metric-geometry/nonpositive-curvature/cat-0-spaces/is-catzero.md)
- [Metric cube complexes and Gromov's link condition](../cube-complexes/metric-cube-complex-and-gromov-link-condition.md), for cube complexes
- [Complete uniform space](../../../../Topology/uniform-spaces/complete-space.md)
- [Compactness of all closed balls](../../../../Topology/metric-spaces/proper-pseudometric-spaces/compactness-of-all-closed-balls.md), for proper spaces
- [Contractible space](../../../../Topology/algebraic-topology/homotopy-theory/contractibility-and-local-contractibility/contractible-space.md)

## Proof depends on

- [Davis complex of a Coxeter system](davis-complex-of-a-coxeter-system.md)
- [Metric cube complexes and Gromov's link condition](../cube-complexes/metric-cube-complex-and-gromov-link-condition.md)
- [Cartan–Hadamard theorem for locally CAT(0) spaces](../cat-0-geometry-and-flat-torus/cartan-hadamard-theorem-for-locally-cat0-spaces.md)
- [Metric convexity, uniqueness of geodesics, and CN inequality in CAT(0) spaces](../cat-0-geometry-and-flat-torus/cat-0-comparison-and-metric-convexity.md), for contractibility
- [Complete, locally compact geodesic spaces are proper](../../../metric-geometry/geodesics-in-metric-spaces/properness-of-geodesic-spaces/proper-space.md)

## Sources

- Michael W. Davis, *The Geometry and Topology of Coxeter Groups*, London Mathematical Society Monographs 32, Princeton University Press, 2008, [publisher catalog](https://press.princeton.edu/books/hardcover/9780691131382/the-geometry-and-topology-of-coxeter-groups), [DOI 10.1515/9781400845941](https://doi.org/10.1515/9781400845941), Chapter 7 (Proposition 7.3.4 and Lemma 7.3.5), Chapter 12 (Theorem 12.2.1(i), Lemma 12.3.1, Corollary 12.3.2 and Theorem 12.3.3) and Appendix I (Theorem I.2.6 for contractibility, Theorem I.2.7, Proposition I.3.4 for completeness, Theorem I.3.5 and Lemma I.7.4).
- Gabor Moussong, *Hyperbolic Coxeter Groups*, Ph.D. thesis, The Ohio State University, 1988 (not read; unverified), to which Davis credits Theorem 12.3.3 and Lemma I.7.4.
