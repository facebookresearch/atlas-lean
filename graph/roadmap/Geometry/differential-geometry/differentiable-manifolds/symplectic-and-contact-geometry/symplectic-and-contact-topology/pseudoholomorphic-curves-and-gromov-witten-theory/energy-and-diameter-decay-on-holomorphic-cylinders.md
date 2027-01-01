# Energy and diameter decay on $J$-holomorphic cylinders

Let $(X,J)$ be a compact almost complex manifold with a smooth Riemannian metric $g$, not necessarily $J$-invariant. Give the cylinder coordinates $(s,\theta)$ with $\theta\in S^1=\mathbb R/(2\pi\mathbb Z)$ and complex structure $j\partial_s=\partial_\theta$. Use the Dirichlet energy

$$
E_g(u;D)=\frac12\int_D\bigl(|\partial_su|_g^2+|\partial_\theta u|_g^2\bigr)\,ds\,d\theta,
$$

writing $E_g(u)$ for the energy on the entire domain and $\operatorname{diam}_g$ for diameter in the Riemannian distance.

There are constants $\hbar,C>0$ depending only on $(X,J,g)$. For $R>0$ let $u:[-R,R]\times S^1\to X$ be smooth and $J$-holomorphic with $E_g(u)<\hbar$. Write $D_T=[-R+T,R-T]\times S^1$ for the cylinder after trimming length $T$ from each end. Then

$$
E_g(u;D_T)\le C e^{-T}E_g(u)\qquad(T\ge 1),
$$

$$
\operatorname{diam}_g u(D_T)\le C e^{-T/2}\sqrt{E_g(u)}\qquad(T\ge 2).
$$

At $T=R$ the middle circle has zero two-dimensional energy. For $T>R$ the middle is empty, with zero energy and image diameter.

## Depends on

- [Small image in the middle of a $J$-holomorphic cylinder](small-image-in-the-middle-of-a-holomorphic-cylinder.md)
- [Nonlinear Cauchy–Riemann operator and $J$-holomorphic curves](nonlinear-cauchy-riemann-operator-and-j-holomorphic-curves.md), for the equation $du\circ j=J\circ du$
- [Riemannian manifold (distance equal to path length)](../../../riemannian-geometry/riemannian-distance-and-lengths-of-curves/riemannian-manifold.md)
- [Riemannian extended distance](../../../riemannian-geometry/riemannian-distance-and-lengths-of-curves/riemannian-extended-distance.md)
- [Energy–area identity for $J$-holomorphic curves](energy-identity-for-j-holomorphic-curves.md), for the Dirichlet energy convention, not a symplectic area hypothesis

## Proof depends on

- [Mean-value inequality for $J$-holomorphic curves](mean-value-inequality-for-j-holomorphic-curves.md), for the disk estimate in the tame case
- [Stokes’ theorem for a smooth manifold with boundary](../../../differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md)
- [Wirtinger's inequality for periodic functions](../../../../curves-and-surfaces/plane-and-space-curves/isoperimetric-inequality/wirtinger-inequality-for-periodic-functions.md), applied to the coordinate functions on a circle
- [Length of a path in a manifold](../../../riemannian-geometry/riemannian-distance-and-lengths-of-curves/length-of-a-path-in-a-manifold.md)

## Expansion

- In a small coordinate ball establish the local cylinder estimates, using Stokes and the mean-zero circle inequality for the energy bound. Obtain the diameter estimate from interior derivative bounds and path lengths.
- Use the small-image estimate after discarding one unit at each end. Track the extra unit needed for the diameter estimate and choose constants independent of $R$.

## Sources

- A. Zinger, [*Notes on J-Holomorphic Maps*](https://www.math.stonybrook.edu/~azinger/research/GrConv.pdf), Stony Brook course notes, 10 April 2020, §2.2, p. 12, (2.5)–(2.6); §4.4, Corollary 4.17, p. 35, and proof, p. 37 (both bounds), Proposition 4.16 and Lemma 4.18, pp. 34–36 (local estimates and the circle inequality).
