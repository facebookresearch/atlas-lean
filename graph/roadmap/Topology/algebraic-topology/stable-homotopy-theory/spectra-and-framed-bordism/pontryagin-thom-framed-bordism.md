# Pontryagin–Thom isomorphism for framed cobordism

For every integer $k \ge 0$, the Pontryagin–Thom collapse construction induces a canonical isomorphism $\Phi_k \colon \Omega_k^{\mathrm{fr}} \xrightarrow{\sim} \pi_k^s$ from the $k$-th framed bordism group to the $k$-th stable homotopy group of spheres, assembling into a graded ring isomorphism $\Omega_*^{\mathrm{fr}} \xrightarrow{\sim} \pi_*^s$.

For a framed $k$-manifold $(M, \varphi)$ embedded in $\mathbb{R}^{k+N} \subset S^{k+N} = \mathbb{R}^{k+N} \cup \{\infty\}$, choose an open tubular neighborhood $U \cong M \times \mathbb{R}^N$ identified via $\varphi$. The **Pontryagin–Thom collapse map** $c_{(M, \varphi)} \colon S^{k+N} \to S^N = \mathbb{R}^N \cup \{\infty\}$ projects $U \cong M \times \mathbb{R}^N$ onto the normal fiber $\mathbb{R}^N$ and collapses $S^{k+N} \setminus U$ to $\infty$.

1. For fixed $k \ge 0$ and $N \ge 1$, the collapse map induces a bijection from framed cobordism classes of framed $k$-submanifolds of $\mathbb{R}^{k+N}$ to $\pi_{k+N}(S^N)$, with inverse obtained by smoothly approximating a map $f \colon S^{k+N} \to S^N$ so that $0 \in \mathbb{R}^N \subset S^N$ is a regular value and equipping $M = f^{-1}(0)$ with the pullback framing of $T_0 \mathbb{R}^N$.
2. Stabilization $M \subset \mathbb{R}^{k+N} \hookrightarrow \mathbb{R}^{k+N+1}$ corresponds to suspension $E \colon \pi_{k+N}(S^N) \to \pi_{k+N+1}(S^{N+1})$. Passing to the limit $N \to \infty$ (which stabilizes once $N \ge k + 2$) yields a graded ring isomorphism

$$
\Phi \colon \Omega_*^{\mathrm{fr}} \xrightarrow{\;\sim\;} \pi_*^s = \bigoplus_{k \ge 0} \pi_k(\mathbb{S}),
$$

sending disjoint union to addition and Cartesian product to the composition (equivalently smash) product on $\pi_*^s$.

## Expansion

- Framed tubular neighbourhoods of compact submanifolds, uniqueness of their germs up to ambient isotopy and the relative version for framed cobordisms with prescribed end collars.
- Joint continuity of parametrised collapse maps for framed cobordisms.
- Independence of the based collapse class from the tube and its invariance under framed cobordism in $\mathbb R^{k+N}\times[0,1]$.
- Smooth approximation and transversality to $0$ for based maps of spheres, and relative transversality for based homotopies with prescribed transverse ends.
- The smooth normal framing of a regular fibre, including the boundary restrictions for a homotopy, and independence of its framed cobordism class from the transverse representative.
- The two inverse identities for collapse and regular fibre in fixed codimension.
- The smash product formula for collapse maps of product tubes.
- Compatibility of framed stabilisation with suspension and of disjoint union with addition on based homotopy classes.
- Compatibility of Cartesian product with stable multiplication, including the order of the normal coordinates, the unit and agreement of the smash and composition products.

## Depends on

- [Framed bordism ring](framed-bordism-ring.md)
- [One-point compactification based at infinity](../../../not-yet-classified/pointed-top-cat/one-point-pointed.md)
- [Extension by infinity off a domain](../../../not-yet-classified/partial-proper-map/open-proper-extension-fun.md)
- [Smooth structure on spheres](../../../../Geometry/differential-geometry/differentiable-manifolds/standard-examples/spheres-as-smooth-manifolds/the-unit-sphere-is-an-analytic-manifold.md)
- [Regular values and transverse inverse images](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/regular-level-sets/transverse-inverse-images.md)
- [Homotopy groups as based homotopy classes of sphere maps](../../homotopy-theory/higher-homotopy-groups/homotopy-group-based-sphere-maps.md)
- [Suspension homomorphism on homotopy groups](../unstable-to-stable-and-serre-finiteness/suspension-homomorphism.md)
- [Smash product of based spaces](../smash-product-of-based-spaces.md)
- [Smash product of spectra](../smash-product-of-spectra.md)
- [Comparison of suspension-colimit and spectrum homotopy groups](stabilization-colimit-spectrum-homotopy.md)
- [Homotopy groups of a spectrum](../stable-homotopy-groups.md)

## Proof depends on

- [Framed bordism ring](framed-bordism-ring.md)
- [One-point compactification of a real vector space as a sphere](one-point-vector-space-sphere.md)
- [Properness of the projection $M\times\mathbb R^N\to\mathbb R^N$ for compact $M$](proper-compact-projection.md)
- [Continuity of extension by infinity for an open-domain proper map](../../../not-yet-classified/partial-proper-map/open-proper-extension-fun-continuous.md)
- [Group law on cubical homotopy classes](../../homotopy-theory/higher-homotopy-groups/homotopy-group-group-structure.md)
- [Comparison of suspension-colimit and spectrum homotopy groups](stabilization-colimit-spectrum-homotopy.md)
- [Smooth retraction onto a closed embedded manifold in $\mathbb{R}^n$](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/tubular-smooth-retraction.md)
- [Smooth approximation with a normed vector space as target](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/smooth-approximation-of-continuous-functions/smooth-approximation-of-continuous-maps.md)
- [Approximation by maps having zero as a regular value, compact case](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/thom-transversality-theorem/thom-transversality-compact-source-unifo.md)
- [Transverse inverse images, normal quotients and the boundary restriction](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/regular-level-sets/transverse-inverse-images.md)
- [Freudenthal suspension theorem](../unstable-to-stable-and-serre-finiteness/freudenthal-suspension-theorem.md)

## Sources

- J. W. Milnor, [*Topology from the Differentiable Viewpoint*](https://doi.org/10.1515/9781400881802), Princeton University Press, 1997, Section 7, Theorem (Pontryagin), pp. 42–50 (not read; unverified).
- R. E. Stong, [*Notes on Cobordism Theory*](https://doi.org/10.1515/9781400879977), Princeton University Press, 1968, Chapter II, Theorem, pp. 18–25 (not read; unverified).
- A. A. Kosinski, [*Differential Manifolds*](https://doi.org/10.1016/C2013-0-07410-5), Academic Press, 1993, Chapter IX, Section 5, Theorem 5.5 (not read; unverified).
