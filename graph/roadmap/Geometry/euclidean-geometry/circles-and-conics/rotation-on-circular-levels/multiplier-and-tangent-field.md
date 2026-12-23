# A Jacobian multiplier and the tangent field of a first integral

Let $U\subseteq\mathbb R^2$ be nonempty, open and connected, and let $F:U\to U$ be a smooth diffeomorphism. Let $V:U\to\mathbb R$ be a smooth first integral with no critical points: $V\circ F=V$ and $\nabla V(x)\ne 0$ throughout $U$.

For a smooth function $\mu:U\to\mathbb R$, form the tangent field

$$
X(x)=\mu(x)J\nabla V(x),\qquad J(u,v)=(-v,u),
$$

where $\nabla V=(\partial_1 V,\partial_2 V)$. The following conditions are equivalent:

- $\mu(F(x))=\det(DF(x))\,\mu(x)$ for every $x\in U$.
- $DF(x)X(x)=X(F(x))$ for every $x\in U$.

The determinant is signed. No sign or nonvanishing condition is imposed on $\mu$.

## Depends on

- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): use the subspace topology on $U$.
- [Diffeomorphism of class C^n](../../../differential-geometry/differentiable-manifolds/diffeomorphisms-and-local-diffeomorphisms/diffeomorphism/diffeomorphism-of-class-cn.md): take $n=\infty$.
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): smoothness of $V$ and $\mu$.
- [Jacobian matrix](../../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md): the coordinate derivatives of $F$ and $V$.
- [Determinant of a linear map](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det.md): the multiplier uses the full planar differential.

## Proof depends on

- [The chain rule for gradients](../../../../Analysis/real-functions/multivariable-calculus/gradient/gradient-comp.md): differentiate the first integral identity.
- [The Jacobian is the matrix of the derivative](../../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-eq-to-matrix-fderiv.md): express the differential and its adjoint in orthonormal coordinates.

## Sources

- A. Cima, A. Gasull and V. Mañosa, [*Studying discrete dynamical systems through differential equations*](https://arxiv.org/abs/math/0702121v2), *Journal of Differential Equations* 244 (2008), 630–648, arXiv v2, §1, pp. 2–4 (conditions on $F$ and $\mu$), §2, Theorem 12(ii) and equation (7), pp. 10–12, in dimension two with an everywhere regular first integral.
