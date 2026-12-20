# Four boundary traces determine a rectangular biharmonic plate mode

Fix $b>0$ and an integer $n\ge1$. On $0<x<\pi$, $0<y<b$, consider a static plate mode $u(x,y)=\sin(nx)Y(y)$ with $Y\in C^4([0,b];\mathbb R)$ (derivatives at the endpoints taken within $[0,b]$) and $\Delta^2u=0$. It satisfies $u=u_{xx}=0$ on both vertical edges. For arbitrary real numbers $A,B,C,E$ there is exactly one such mode with

$$
Y(0)=A,\quad Y^{\prime}(0)=B,\quad Y(b)=C,\quad Y^{\prime\prime}(b)=E.
$$

Explicitly, set $z=nb$, $h=C-A\cosh z-(B/n)\sinh z$, and $k=E-n^2C$. Then

$$
Y(y)=A\cosh(ny)+(B/n)\sinh(ny)+P\bigl(\sinh(ny)-ny\cosh(ny)\bigr)+Qy\sinh(ny),
$$

where $(P,Q)$ solves

$$
\begin{pmatrix}\sinh z-z\cosh z&b\sinh z\\-2n^2\sinh z&2n\cosh z\end{pmatrix}
\binom{P}{Q}=\binom{h}{k}.
$$

The determinant is $2n(\sinh z\cosh z-z)>0$. This is a single-mode result: no convergence of a series of boundary data is required.

## Depends on

- [Laplacian on a vector space as a sum of second directional derivatives](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md): in the Cartesian plate coordinates $\Delta=\partial_x^2+\partial_y^2$.
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the class $C^4([0,b])$ of the height profile $Y$, with derivatives within the closed interval.
- [Complex sine](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-sine.md): the page uses sine at real arguments.
- [Complex hyperbolic sine](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-hyperbolic-sine.md): the page uses hyperbolic sine at real arguments.
- [Complex hyperbolic cosine](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-hyperbolic-cosine.md): the page uses hyperbolic cosine at real arguments.

## Proof depends on

- [Second derivative of a Dirichlet sine eigenfunction](../../../Analysis/ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-sine-iterated-deriv-two.md)
- [Carathéodory solutions of linear systems with locally integrable inputs](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/caratheodory-solutions-of-linear-systems-with-locally-integrable-inputs.md)
- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Expansion

A good expansion links:

- A page for the reduction of a sine mode: for $Y\in C^4$, $\Delta^2\bigl(\sin(nx)Y(y)\bigr)=\sin(nx)\,(D_y^2-n^2)^2Y(y)$.
- A page for the solutions of $(D^2-n^2)^2Y=0$ on an interval: the span of $\cosh(ny)$, $\sinh(ny)$, $y\cosh(ny)$ and $y\sinh(ny)$.
- A page for the inequality $\sinh z\cosh z>z$ for every $z>0$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=253), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 6.B, Example 6.B.2, printed pp. 243–244. Equations (6.B.12)–(6.B.15) specify the homogeneous biharmonic equation and exemplify the two pairs of horizontal traces. See also Chapter 1, printed p. 4, for the plate model.

The main result is derived here.
