# First variation of the area density on one sheet

Let $M\subset\mathbb R^3$ be a compact smooth embedded surface with smooth, possibly empty boundary. Let $F_t:M\to\mathbb R^3$ depend smoothly on $(t,p)$ for $|t|<\varepsilon$, where $\varepsilon>0$ and $F_0(p)=p$. Write $V(p)=\partial_t F_t(p)|_{t=0}$ and let $V^\top$ be its orthogonal projection onto the tangent planes of $M$.

At $p\in M$ choose an orthonormal basis $e_1,e_2$ of $T_pM$. Define the Gram matrix $G(t,p)$ and the area factor $J_t(p)$ relative to the original sheet by

$$
G_{ij}(t,p)=\langle d(F_t)_p(e_i),d(F_t)_p(e_j)\rangle,\qquad
J_t(p)=\sqrt{\det G(t,p)}.
$$

For a smooth field $W:M\to\mathbb R^3$ write $\operatorname{div}_M W(p)=\sum_{i=1}^2\langle dW_p(e_i),e_i\rangle$. With either local unit normal $N$ and $H=\tfrac12\operatorname{tr}(-dN)$ on the tangent plane, the pointwise first variation is

$$
\left.\frac{d}{dt}\right|_{t=0}J_t(p)
=\operatorname{div}_M V(p)
=\operatorname{div}_M(V^\top)(p)-2\langle H(p)N(p),V(p)\rangle.
$$

## Depends on

- [Boundary of a manifold](../../../../differentiable-manifolds/smooth-structures/interior-and-boundary-of-a-manifold/boundary-of-a-manifold.md)
- [Differential of a map in manifold charts](../../../../differentiable-manifolds/derivatives/derivatives-and-tangent-maps-on-manifolds/derivative-of-a-map-between-manifolds/the-derivative-of-a-map-at-a-point.md)
- [Unsigned area and the tangential Jacobian](../../smooth-embedded-surface-patches/unsigned-area.md)
- [Tangent projection and local unit normals](../../smooth-embedded-surface-patches/normal-lines-and-sides.md)
- [The shape operator and its half-trace on an oriented patch](../../smooth-embedded-surface-patches/fundamental-forms-and-gauss-bonnet/second-fundamental-form-and-gauss-map.md)

## Proof depends on

- [Symmetry of mixed partial derivatives](../../../../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md) (time and surface coordinates)
- [Jacobi’s formula](../../../../../../LinearAlgebra/determinants-and-matrix-identities/derivatives-of-determinants/jacobi-s-formula/jacobi-det-derivative.md) (the Gram matrix at time zero is the identity)
- [Derivative of a normal field along a sheet](../normal-derivative.md)

## Sources

- Brian White, [*Lectures on Minimal Surface Theory*](https://arxiv.org/pdf/1308.3325v4#page=3), IAS/Park City Mathematics Institute lecture notes, 2016 revision, §1, Theorem 1, pp. 3–5: tangent trace on p. 3, derivative of the area factor on p. 4 and normal contribution on p. 5. White’s mean curvature vector is the full trace, here $2HN$.
- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=330), Université Paris-Saclay, M1, 2025–26, §8.4.2, pp. 330–331, (54) and (56), for the sign and the half-trace convention.
