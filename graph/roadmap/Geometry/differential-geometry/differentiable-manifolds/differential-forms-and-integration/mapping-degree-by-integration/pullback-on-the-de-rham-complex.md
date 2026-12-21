# Pullback on the de Rham complex

Let $f:M\to N$ be a smooth map of finite-dimensional Hausdorff second-countable smooth real manifolds without boundary. Write $\Omega^k(X)$ for the smooth real $k$-forms on $X$. For each integer $k\ge 0$, the following rule defines a real linear map $f^*:\Omega^k(N)\to\Omega^k(M)$. For $x\in M$ and $v_1,\ldots,v_k\in T_xM$, set

$$
(f^*\alpha)_x(v_1,\ldots,v_k)
=\alpha_{f(x)}(df_xv_1,\ldots,df_xv_k).
$$

For $k=0$ this is composition with $f$. The maps in successive degrees commute with the exterior derivative $d$: for each $\alpha\in\Omega^k(N)$,

$$
d(f^*\alpha)=f^*(d\alpha).
$$

In particular, pullback takes closed forms to closed forms and exact forms to exact forms. For another smooth map $g:N\to P$ between such manifolds, $(g\circ f)^*=f^*\circ g^*$ on forms.

## Depends on

- [Topological manifold](../../../../../Topology/manifolds-geometric-topology/topological-manifold.md)
- [Smooth manifold](../../smooth-structures/smooth-manifold/manifold-of-smoothness-class-n.md)
- [Smooth map](../../smooth-maps-between-manifolds/smooth-map-between-manifolds/map-of-class-cn.md)
- [Tangent space at a point](../../smooth-structures/smooth-manifold/tangent-space-at-a-point.md)
- [Differential at a point](../../derivatives/derivatives-and-tangent-maps-on-manifolds/derivative-of-a-map-between-manifolds/the-derivative-of-a-map-at-a-point.md)
- [Smooth global forms](../manifold-differential-forms/global-forms.md)
- [Exterior derivative on global forms](../manifold-differential-forms/d.md)
- [The de Rham complex, closed forms and exact forms](../compactly-supported-forms-and-duality/de-rham-cohomology/de-rham-complex-and-cohomology.md)

## Proof depends on

- [Tangent map](../../derivatives/derivatives-and-tangent-maps-on-manifolds/derivative-of-a-map-between-manifolds/the-tangent-map-of-a-map.md)
- [Smoothness of the tangent map](../../derivatives/smoothness-of-tangent-maps/regularity-of-the-map-on-tangent-bundles.md)
- [Chain rule for the differential](../../derivatives/derivatives-and-tangent-maps-on-manifolds/chain-rule-on-manifolds/chain-rule-for-the-derivative.md)
- [Composition of smooth maps](../../smooth-maps-between-manifolds/smooth-map-between-manifolds/composition-of-cn-maps.md)
- [Forms and their coordinate derivatives](../stokes-theorem-on-manifolds-with-boundary/real-differential-forms-up-to-a-smooth-boundary.md), in interior charts.
- [The exterior derivative laws](../manifold-differential-forms/exterior-theory.md), in particular $d^2=0$.

## Sources

- Andreas Čap, [*Analysis on Manifolds*](https://www.mat.univie.ac.at/~cap/files/AnaMF.pdf), University of Vienna, spring 2024, Definition 1.6, §3.5, (3.11), p. 55, Theorem 3.6(5) and its proof, pp. 59–60, and Proposition 4.8(2), p. 81.
- Chris Wendl, [*Differential Geometry I and II*](https://www.mathematik.hu-berlin.de/~wendl/Sommer2022/Diffgeo2/lecturenotes.pdf), Humboldt University of Berlin, 2021–22, Propositions 9.18 and 13.25 for linearity, compatibility with $d$ and preservation of closed and exact forms.
- Lorenzo Sadun, [*Notes on Differential Forms*](https://arxiv.org/pdf/1604.07862v1#page=34), 2016, ch. 5 §2, pp. 34–35, for the action on representatives and the order of composition.
