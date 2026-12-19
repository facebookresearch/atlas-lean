# Extrema of the length of a Killing field

Rotation of the round two-sphere fixes the poles but moves the equator fastest. Both are critical sets of the same smooth function. What can an extremum of that function tell us on a manifold where no axis of rotation is given?

Let $X$ be a smooth Killing field on a smooth finite-dimensional Riemannian manifold with positive definite metric and Levi-Civita connection $\nabla$. Write $f=\langle X,X\rangle/2$ and $A_p(v)=\nabla_v X$. Unlike the length itself, $f$ is smooth even at a zero. The first two results are local at interior points; they do not require completeness. In the compact results, **closed** means compact without boundary, and the manifold is nonempty. Sectional curvature has the sign for which the unit sphere has curvature $+1$.

## Expansion

1. **Critical points.** The gradient is $-\nabla_X X$: at $p$, the differential of $f$ vanishes precisely when $X_p$ belongs to the kernel of $A_p$. Neither $X_p$ nor the whole map $A_p$ has to vanish at a critical point.
2. **Second derivative along a geodesic.** For every $v\in T_pM$, the second derivative of $f$ along the local affinely parametrised geodesic with initial velocity $v$ is $\nabla^2 f_p(v,v)=|A_p v|^2-\langle R(v,X_p)X_p,v\rangle$. For a general extending field $V$, the iterated derivative $V(Vf)$ includes the additional term $df(\nabla_V V)$.
3. **Vanishing under a Ricci bound.** On a closed connected manifold with nonpositive Ricci curvature every Killing field is parallel. If Ricci is also negative definite at one point, every such field vanishes everywhere. In dimension at least two, strictly negative sectional curvature gives the same vanishing directly at a maximum of $f$.
4. **A zero under positive sectional curvature (Berger).** On a closed even-dimensional manifold of strictly positive sectional curvature, every Killing field vanishes somewhere. On the same closed even-dimensional manifold with merely nonnegative sectional curvature, a nowhere-zero Killing field instead forces a plane of zero sectional curvature at each minimum of $f$.

The bracket contraction and the differentiated diagonal equation supply the cancellation in Paulin’s direct proof of result 2 (Exercise E.71(1)–(2), p. 363). The remaining step in that calculation is to introduce curvature by commuting covariant derivatives. The global Ricci argument separately uses the vanishing integral of the Laplacian on a closed manifold.

## Why the extrema differ

Metric compatibility gives $df_p(v)=\langle A_p v,X_p\rangle$. Killing's equation makes $A_p$ skew-adjoint, so this is $-\langle v,A_p X_p\rangle$. For the second derivative, restrict $X$ to a short affine geodesic $\gamma$ and call the resulting field $J$. Local isometries from the flow of $X$ carry geodesics to geodesics; differentiating this variation with respect to the flow parameter gives the local Jacobi equation $D_t^2J=-R(J,\dot\gamma)\dot\gamma$. Thus two derivatives of $\langle J,J\rangle/2$ give $|D_tJ|^2+\langle D_t^2J,J\rangle$. Curvature symmetry exchanges the two pairs in the curvature term, giving result 2. The acceleration correction disappears because $D_t\dot\gamma=0$, not because the geodesic has unit speed.

For the Ricci bound, sum result 2 over an orthonormal basis at each point. With $\Delta=\operatorname{div}\operatorname{grad}$ this reads

$$
\Delta f=|A|_{\mathrm{HS}}^2-\operatorname{Ric}(X,X),\qquad |A|_{\mathrm{HS}}^2=\sum_i |A e_i|^2.
$$

This is a pointwise trace; the global step is different. On a closed oriented manifold, Stokes' theorem applied to the contraction of the volume form with $\operatorname{grad} f$ gives integral zero for $\Delta f$. Without an orientation, lift to the orientation double cover with the pulled-back metric: it is closed and oriented, and the integral there is twice the integral against the Riemannian volume density below. When Ricci is nonpositive, both $|A|_{\mathrm{HS}}^2$ and $-\operatorname{Ric}(X,X)$ are continuous and nonnegative. Their zero integral forces both to vanish at every point. A negative definite Ricci tensor at $q$ now gives $X_q=0$; a parallel field has constant norm on a connected manifold. For strictly negative sectional curvature there is also a directional argument: at a positive maximum take a nonzero $v$ perpendicular to $X_p$. Result 2 would make the Hessian positive in that direction.

At a positive minimum, by contrast, $x=X_p$ is nonzero and $A_p x=0$. The orthogonal complement of $\ker A_p$ is invariant under $A_p$, and the restriction to it is invertible. In an orthonormal basis its matrix $B$ satisfies $B^T=-B$. Taking determinants shows that its dimension, the rank of $A_p$, must be even. In even ambient dimension the kernel therefore has even dimension too. Choose $v$ in it independent of $x$. The minimum gives

$$
0\leq\nabla^2 f_p(v,v)=-K(\operatorname{span}(v,x))\bigl(|v|^2|x|^2-\langle v,x\rangle^2\bigr).
$$

Here $K$ is evaluated only on the plane of the two independent vectors. The last factor is positive. Positive sectional curvature is impossible on this plane; a weak lower bound of zero forces equality on the plane, not flatness of the manifold. This argument uses a particular plane, not a Ricci trace.

## Examples and limits

- Rotation about the vertical axis on the unit $S^2$ has $2f=1-z^2$. Its two poles are zeros, whereas its equator is a critical set with positive length. At a pole the derivative is a nonzero infinitesimal rotation; compare the [skew-linear Euclidean model](../killing-vector-fields-on-euclidean-space/is-killing-vector-field-continuous-linea.md).
- On the unit $S^3\subset\mathbb C^2$, the isometries $z\mapsto e^{it}z$ have generator $iz$ of constant length one. Thus the even dimension in Berger's conclusion matters.
- A [constant Euclidean field](../killing-vector-fields-on-euclidean-space/is-killing-vector-field-const.md) descends to a parallel translation field on a flat torus and can have positive constant length. On a closed hyperbolic surface times a circle, the circle field is another such example: Ricci is nonpositive, with negative directions and negative scalar curvature, but not negative definite anywhere.
- In the complete hyperbolic upper half-plane with metric $y^{-2}(dx^2+dy^2)$, horizontal translation gives $X=\partial_x$ and $2f=y^{-2}$. There is no maximum; completeness does not replace compactness in the vanishing argument.

## Depends on

- [Killing's equation for the covariant derivative](is-killing-vector-field.md)
- [Pairing with the Riemannian gradient](../../riemannian-gradient-and-hessian/inner-riemannian-gradient.md) and [the covariant Hessian](../../riemannian-gradient-and-hessian/hessian.md)
- [The Riemann curvature endomorphism](../../curvature-of-riemannian-manifolds/riemann-curvature.md), [sectional curvature](../../curvature-of-riemannian-manifolds/sectional-curvature.md) and [Ricci contraction](../../curvature-of-riemannian-manifolds/ricci.md)

## Proof depends on

- [Metric compatibility](../../levi-civita-connection/is-metric-compatible.md) and [the metric Lie-derivative criterion](is-killing-vector-field-iff-mvfderiv-inn.md)
- [Covariant differentiation along a curve at a parameter value](../../covariant-derivatives-along-curves-jacobi-fields/has-covariant-deriv-along.md) for the geodesic calculation
- [Orthonormal bases in finite dimension](../../../../../../Analysis/hilbert-spaces/orthonormal-basis-existence-finite-dimensional.md) and [the Laplace–Beltrami trace and sign](../../spectral-geometry/laplace-beltrami-operator/laplacian.md)
- [Riemannian volume](../../riemannian-volume/riemannian-volume.md) for the density; the integral identity uses Stokes' theorem as described below.
- [Rank–nullity](../../../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md); the even rank is the determinant argument above.
- [Bracket contraction for a Killing field](killing-field-bracket-contraction.md)
- [Differentiating Killing's equation on the diagonal](differentiate-killing-equation-on-the-diagonal.md)

## Sources

- Frédéric Paulin, [*Groupes et géométries*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_georiem.pdf), 2026–27, E.70, pp. 358–359, especially (159); solution, pp. 369–371. The maximum argument is on p. 370 and the minimum argument concludes on p. 371.
- Mark McLean, [*Bochner Technique*](https://www.math.stonybrook.edu/~markmclean/MAT569-spring2020/Bochner.pdf), MAT 569, Prop. 0.21 (p. 8) for the derivative and trace identities, Prop. 0.23 (p. 9) for the integral proof, and Thm. 0.28 (p. 11) for Berger's argument. In the last proof the displayed negative Hessian uses **positive** sectional curvature, as in the theorem's hypothesis.
- Leon Roschig, [*A Bochner Technique for Foliations With Non-Negative Transverse Ricci Curvature*](https://arxiv.org/pdf/2301.05914v2), §1, Thm. 1.1, p. 2, states the one-point Ricci conclusion in the oriented case. For the integration step see Reyer Sjamaar, [*Manifolds and Differential Forms*](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf), §9, Thm. 9.9, p. 119.
- Jean Gallier and Jocelyn Quaintance, [*Differential Geometry and Lie Groups: A Computational Perspective*, I](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf), §§18.4–5, Prop. 18.10 and Problem 18.8, pp. 542–545, for skew-adjointness and the geodesic restriction problem. The [Tau Ceti curvature identity and interval Jacobi equation](https://github.com/TauCetiProject/TauCeti/blob/57da32e3513e1f8eb468a9f7c25c13c3e8079d77/TauCeti/Geometry/Manifold/Riemannian/Killing/Basic.lean#L288-L443) supply the local derivative used in result 2 (lines 288, 408 and 439).
