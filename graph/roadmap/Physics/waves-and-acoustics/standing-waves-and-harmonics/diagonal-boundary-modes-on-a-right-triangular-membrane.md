# Diagonal boundary modes on a right triangular membrane

Let $T=\{(x,y):0<y<x<\pi\}$. Impose zero displacement on $y=0$ and $x=\pi$. For positive integers $p,q$ put $S_{pq}(x,y)=\sin(px)\sin(qy)$. The following spatial modes solve $-\Delta u=(p^2+q^2)u$ on $T$:

- For zero displacement on the diagonal $x=y$, take $u=S_{pq}-S_{qp}$ with $p\ne q$.
- For zero normal derivative on that diagonal, take $u=S_{pq}+S_{qp}$; $p=q$ is allowed.

Linear combinations within a common eigenvalue obey the same boundary conditions when the same sign is used; a nonzero such combination is again an eigenfunction. The Neumann condition on the diagonal does not replace the Dirichlet conditions on the other two edges.

## Depends on

- [Sine basis functions on $[0, 1]$](../../../Analysis/ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-basis-fun.md): use the unnormalized sine factors on $(0,\pi)$; they arise by rescaling the unit interval.
- [Directional derivative from the gradient](../../../Analysis/real-functions/multivariable-calculus/gradient/has-deriv-at-line-of-has-fderiv-at.md): the normal derivative on the open diagonal edge evaluates the gradient in direction $(-1,1)/\sqrt2$.

## Proof depends on

- [Second derivative of a Dirichlet sine eigenfunction](../../../Analysis/ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-sine-iterated-deriv-two.md): scaling to the interval of length $\pi$ gives the second derivative $-p^2\sin(px)$ for the first factor and $-q^2\sin(qy)$ for the second.
- [Laplacian comp linear Isometry Equiv](../../../Analysis/potential-theory/fundamental-solutions-of-the-laplacian/laplacian-comp-linear-isometry-equiv.md): the reflection $(x,y)\mapsto(y,x)$ preserves the Laplacian and exchanges $S_{pq}$ with $S_{qp}$. The odd combination vanishes on the fixed diagonal. The even combination has zero normal derivative because reflection reverses the normal.
- [Orthonormality of the sine basis on the unit interval](../../../Analysis/ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-product-integral.md): for $p\ne q$ the rescaled sine factors are orthogonal on $(0,\pi)$. The two distinct products are orthogonal on the square and cannot cancel identically there; their symmetric or antisymmetric combination is determined on the square by its restriction to either half.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=389), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.3.2, Example 13.3.1, (13.3.1), p. 373 (square sine modes and eigenvalues), and Example 13.3.2(a)–(b), p. 379 (difference or sum on the half-square with the indicated diagonal boundary condition).
