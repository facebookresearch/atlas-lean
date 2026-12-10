# Moussong's theorem: the Davis complex is CAT(0)

For every finitely generated Coxeter system $(W, S)$, the Davis complex $\Sigma(W, S)$ equipped with its Moussong piecewise Euclidean metric is a complete, proper, contractible $\mathrm{CAT}(0)$ space on which $W$ acts properly discontinuously and cocompactly by isometries with strict fundamental domain $K$; in particular, every finitely generated Coxeter group is a $\mathrm{CAT}(0)$ group.

**Theorem (Moussong, 1988; Davis, Theorems 12.3.3, 12.6.1, and 18.3.1).** Let $(W, S)$ be a Coxeter system with $S$ finite.

1. Equipped with the Moussong piecewise Euclidean Coxeter-cell metric, the Davis complex $\Sigma(W, S)$ is a complete, proper, finite-dimensional $\mathrm{CAT}(0)$ metric space (hence contractible; in particular, when $(W, S)$ is right-angled, $\Sigma(W, S)$ is a $\mathrm{CAT}(0)$ cube complex). More generally, for any Tits building $\Delta$ of finite Coxeter type $(W, S)$, its Davis realization $|\Delta|_D$ is a complete $\mathrm{CAT}(0)$ metric space (Davis, Theorem 18.3.1).
2. The left-translation action $W \curvearrowright \Sigma(W, S)$ is properly discontinuous (vertex stabilizers are conjugates of finite spherical subgroups $W_T$) and cocompact (with compact strict fundamental domain $K$), so every finitely generated Coxeter group $W$ is a $\mathrm{CAT}(0)$ group.
3. (**Moussong's hyperbolicity criterion.**) A finitely generated Coxeter group $(W, S)$ is word-hyperbolic if and only if $W$ contains no subgroup isomorphic to $\mathbb{Z}^2$ — equivalently, there is no subset $T \subseteq S$ such that $(W_T, T)$ is an irreducible affine Coxeter group of rank $\ge 3$, and no pair of disjoint commuting subsets $T_1, T_2 \subseteq S$ with both $W_{T_1}$ and $W_{T_2}$ infinite.

## Expansion

Decompose Moussong's theorem into four modular components:

1. **Simple connectivity and proper cocompact action of $\Sigma(W, S)$**: $W$ acts properly (stabilizers are finite spherical coset stabilizers $w W_T w^{-1}$) and cocompactly (compact fundamental chamber $K$), and $\Sigma(W, S)$ is simply connected because the Coxeter relations $(st)^{m_{st}} = 1$ ($m_{st} < \infty$) are precisely the boundaries of the $2$-cells of $\Sigma(W, S)$.
2. **Moussong's spherical link lemma (Davis, Lemma 12.3.1)**: every vertex link $\operatorname{Lk}(v, \Sigma(W, S))$ is a piecewise spherical simplicial complex satisfying the metric flag condition (every set of vertices pairwise joined by edges whose angle matrix is positive definite spans a simplex) with all edge lengths $\ge \pi/2$, hence is $\mathrm{CAT}(1)$.
3. **Cartan–Hadamard passage to global $\mathrm{CAT}(0)$**: finitely many Euclidean Coxeter-cell shapes plus $\mathrm{CAT}(1)$ links imply $\Sigma(W, S)$ is locally $\mathrm{CAT}(0)$, and simple connectivity upgrades it to globally $\mathrm{CAT}(0)$ (with the same link condition extending to the Davis realization $|\Delta|_D$ of any finite-rank building $\Delta$).
4. **Hyperbolicity characterization via the Flat Plane Theorem**: applying the Flat Plane Theorem (Bridson–Haefliger, Theorem III.H.1.5 — a proper cocompact $\mathrm{CAT}(0)$ space is $\delta$-hyperbolic if and only if it contains no isometrically embedded Euclidean plane $\mathbb{E}^2$) together with Moussong's analysis of flat planes in $\Sigma(W, S)$ reduces non-hyperbolicity to affine or product special subgroups producing $\mathbb{Z}^2$.

## Depends on

- [Davis complex of a Coxeter system](davis-complex-of-a-coxeter-system.md)
- [Tits buildings and apartments](tits-building-and-apartments.md)
- [CAT(0) space](../../../metric-geometry/nonpositive-curvature/cat-0-spaces/is-catzero.md)
- [CAT(0) groups](../cat-0-geometry-and-flat-torus/cat0-group-definition.md)
- [Word-hyperbolic groups](../../hyperbolic-groups/is-hyperbolic.md)

## Proof depends on

- [Davis complex of a Coxeter system](davis-complex-of-a-coxeter-system.md)
- [Metric cube complexes and Gromov's link condition](../cube-complexes/metric-cube-complex-and-gromov-link-condition.md)
- [Basic algebraic and algorithmic properties of CAT(0) groups](../cat-0-geometry-and-flat-torus/cat0-group-basic-properties.md)

## Sources

- Gabor Moussong, *Hyperbolic Coxeter Groups*, Ph.D. thesis, The Ohio State University, 1988, Chapter 1.
- Michael W. Davis, *The Geometry and Topology of Coxeter Groups*, London Mathematical Society Monographs 32, Princeton University Press, 2008, [publisher catalog](https://press.princeton.edu/books/hardcover/9780691131382/the-geometry-and-topology-of-coxeter-groups), Chapter 12 (Theorems 12.3.3 and 12.6.1) and Chapter 18 (Theorem 18.3.1).
- Martin R. Bridson and André Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der mathematischen Wissenschaften 319, Springer, 1999, [DOI 10.1007/978-3-662-12494-9](https://doi.org/10.1007/978-3-662-12494-9), Chapter III.H, Theorem III.H.1.5 (Flat Plane Theorem).
