# Zeros of a constant vector projected onto a surface

Shine light on a closed surface along a fixed unit vector $a$. The height $h_a(p)=\langle p,a\rangle$ stops changing to first order precisely where the tangent plane is perpendicular to the light. Its gradient supplies a tangent field whose zeros remember the **two** normal directions, even though projecting a vector onto the plane makes no choice of side. Let $M\subset\mathbb R^3$ be smooth, compact, connected and without boundary, oriented by its chosen unit normal $N$ relative to the ambient orientation; give $S^2$ its outward orientation.

The [normal-offset test for squared distance](../parallel-sheets.md) concerns a different function: it is degeneracy at a critical point, not criticality alone, that detects a focal centre. For height, the relevant genericity is regularity of the two opposite normal directions.

## Expansion

- For the induced metric, $X_a=a-\langle a,N\rangle N$ is the gradient of $h_a$: pairing with a tangent vector $u$ gives $\langle a,u\rangle=dh_a(u)$. Its zero set is the disjoint union of the fibres of $N$ over $a$ and $-a$.
- At a zero put $\epsilon=\langle a,N(p)\rangle\in\{1,-1\}$. Differentiating the projection gives $D_uX_a=-\epsilon\,dN_p(u)$, since $dN_p(u)\perp a$ there. This derivative is tangent and represents both the linearisation of the field at its zero and the Hessian endomorphism of the height.
- When $a$ and $-a$ are regular, the height has only nondegenerate critical points. In a tangent chart the local index is the winding of the nonzero field around a small circle. On that circle its linear part dominates the remainder, so this winding is the sign of the determinant of the linearisation. The scalar $-\epsilon$ occurs twice in that determinant: the index is $\operatorname{sgn}K(p)$ on **either** fibre, positive for a nondegenerate extremum and negative for a saddle.
- Summing the indices on $N^{-1}(a)$ gives $\deg N$, and summing on $N^{-1}(-a)$ gives the same integer. Apply Poincaré–Hopf to this one field on $M$: the full sum is $\chi(M)$, hence $2\deg N=\chi(M)$. Neither signed sum alone counts all of the zeros.
- [Local index is independent of the parametrization](local-index-change-of-parametrization.md) explains why the winding does not depend on the chosen chart. Computing its value at a nondegenerate zero requires the separate determinant-sign rule.

## Depends on

- [Orienting a smooth surface in three-space](../../orientation-of-an-embedded-surface.md)
- [The shape operator and the derivative of the unit normal](../normal-derivative.md)
- [Principal curvatures, their product and the normal map’s area factor](../quadratic-contact.md)
- [Local signs and opposite regular directions of the normal map](signed-normal-fibres.md)
- [Gradient for the induced Riemannian metric](../../../../differentiable-manifolds/riemannian-geometry/riemannian-gradient-and-hessian/riemannian-gradient.md)
- [The covariant Hessian](../../../../differentiable-manifolds/riemannian-geometry/riemannian-gradient-and-hessian/hessian.md)
- [Morse functions and their local coordinates](../../../../differentiable-manifolds/differential-topology/morse-theory/is-morse-function.md)

The local index of an isolated zero is the degree of the normalised field on a small circle in tangent coordinates. The Euler characteristic $\chi(M)$ of a closed surface: the alternating count of cells in a finite cell decomposition.
- [Local index is independent of the parametrization](local-index-change-of-parametrization.md)

## Proof depends on

- [Pairing the Riemannian gradient with a tangent vector](../../../../differentiable-manifolds/riemannian-geometry/riemannian-gradient-and-hessian/inner-riemannian-gradient.md)

The Poincaré–Hopf index theorem: for a smooth tangent field with isolated zeros on a closed smooth surface, the sum of their local indices is its Euler characteristic.
- [Poincaré–Hopf index theorem on closed surfaces](../../smooth-embedded-surface-patches/fundamental-forms-and-gauss-bonnet/poincare-hopf-index-theorem-on-surfaces.md)

## Sources

- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=246), M1 Orsay, 2025–26, E.80(2–3), p. 246 (local index); E.84(2,4,5), pp. 247–248 (tangent projection and the half-sum); p. 257, note 144 (index sum on a compact manifold). For the distance comparison, see §8.3, Lemma 8.11(1), p. 324: it is the **degenerate** critical points of squared distance that detect focal centres, correcting the first equivalence as printed in E.84(3).
- Lorenzo Sadun, [*Notes on Differential Forms*](https://arxiv.org/pdf/1604.07862v1#page=57), ch. 6 §4, proof of Thm. 4.3 and Ex. 11, pp. 57–58. The even-dimensional proof uses a projected vector; in dimension two the determinant calculation above supplies the index requested in the exercise.
