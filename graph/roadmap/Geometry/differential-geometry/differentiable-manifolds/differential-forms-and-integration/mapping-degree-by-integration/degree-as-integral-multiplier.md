# The multiplier of the top-form integral

Let $M$ and $N$ be closed oriented smooth real manifolds of the same dimension $n\ge 1$, Hausdorff and second countable. Closed means compact without boundary. Assume $N$ is nonempty and connected; $M$ need not be connected.

For each smooth map $f:M\to N$ there is a unique real number $D(f)$, called its **degree**, such that for every smooth real $n$-form $\omega$ on $N$,

$$
\int_M f^*\omega = D(f)\int_N\omega.
$$

In particular, for any smooth real $n$-form $\eta$ on $N$ with $\int_N\eta=1$, the degree is $D(f)=\int_M f^*\eta$.

## Remarks

If $N$ is disconnected, let $N_1,\ldots,N_r$ be its connected components and let $f_j:f^{-1}(N_j)\to N_j$ be the restriction of $f$, with the induced orientations. For each smooth real $n$-form $\omega$ on $N$, the contribution of $N_j$ is $I_j=\int_{f^{-1}(N_j)} f^*\omega$. In this notation,

$$
\int_M f^*\omega=\sum_{j=1}^r I_j,\qquad
I_j=D(f_j)\int_{N_j}\omega|_{N_j}.
$$

Paulin gives the disjoint-union rule in remark (3) after Proposition 6.38, p. 255 (not read; unverified) and the multiplier identity for a connected target, here $N_j$, in §6.6.1, pp. 269–270 (not read; unverified).

**Counterexample.** Inclusion of the first circle in two disjoint oriented circles gives coefficients $(1,0)$, so no single multiplier works in general.

## Depends on

- [Closed manifold, not required to be connected](../../../../../Topology/manifolds-geometric-topology/closed-topological-manifold.md)
- [Connected space](../../../../../Topology/general-topology/connectedness/connected-space.md)
- [Smooth manifold](../../smooth-structures/smooth-manifold/manifold-of-smoothness-class-n.md)
- [Smooth orientation](../orientations-of-manifolds/is-smooth-orientation.md)
- [Smooth map](../../smooth-maps-between-manifolds/smooth-map-between-manifolds/map-of-class-cn.md)
- [Smooth global forms](../manifold-differential-forms/global-forms.md)
- [Differential at a point](../../derivatives/derivatives-and-tangent-maps-on-manifolds/derivative-of-a-map-between-manifolds/the-derivative-of-a-map-at-a-point.md)
- [Pullback on the de Rham complex](pullback-on-the-de-rham-complex.md)
- [Integral of a compactly supported top form](../stokes-theorem-on-manifolds-with-boundary/integral-of-a-compactly-supported-top-form.md)

## Proof depends on

- [The de Rham complex and ordinary cohomology](../compactly-supported-forms-and-duality/de-rham-cohomology/de-rham-complex-and-cohomology.md)
- [Pullback commutes with exterior differentiation](pullback-on-the-de-rham-complex.md)
- [Stokes' theorem](../stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md) with empty boundary.
- [Integrating a top de Rham class](integrating-a-top-class.md) on the source.
- [Ordinary and compactly supported forms on a compact manifold](../compactly-supported-forms-and-duality/proper-pullback-and-gluing-by-zero.md)
- [The top-degree integration isomorphism](../compactly-supported-forms-and-duality/finite-cover-wedge-duality.md) on the connected oriented target.
- [A unit-integral top form in a chart](unit-integral-form-in-a-chart.md)
- [Smooth partitions of unity](../../smooth-bump-functions-and-partitions-of-unity/partition-of-unity-existence.md) for chart integration.

## Sources

- Frédéric Paulin, *Géométrie différentielle élémentaire*, ENS course notes, 2006–07, Porisme 6.54, p. 268, and §6.6.1, pp. 269–270 (not read; unverified), the integration square and the formula with a nonzero integral, here for a smooth map.
- Victor Guillemin, [*Theory of Differential Forms*, ch. 4](https://math.mit.edu/classes/18.952/2015SP/docs/chapter4.pdf#page=62), MIT 18.952, spring 2015, Definition 4.1.3 and Theorem 4.7.3, pp. 143 and 203, for the integral formula and normalisation for a proper smooth map between compact oriented submanifolds of Euclidean spaces with connected target.
- Lorenzo Sadun, [*Notes on Differential Forms*](https://arxiv.org/pdf/1604.07862v1#page=52), 2016, ch. 6 §2, Theorem 2.1 and the discussion on pp. 52–54, for the top class on the connected target.
- Tau Ceti Project, [Differential geometry roadmap, §§10.1–10.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/DifferentialGeometry/README.md#L2681-L2766) (not read; unverified).
