# Four boundary traces determine a rectangular biharmonic plate mode

Fix $b>0$ and an integer $n\ge1$. On $0<x<\pi$, $0<y<b$, consider a static plate mode $u(x,y)=\sin(nx)Y(y)$ with $\Delta^2u=0$. It satisfies $u=u_{xx}=0$ on both vertical edges. For arbitrary real numbers $A,B,C,E$ there is exactly one such mode with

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

- [Laplacian on a vector space as a sum of second directional derivatives](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md): in the Cartesian plate coordinates $\Delta=\partial_x^2+\partial_y^2$, applied twice to the smooth mode.

## Proof depends on

- [Second derivative of a Dirichlet sine eigenfunction](../../../Analysis/ordinary-differential-equations/green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-sine-iterated-deriv-two.md): after rescaling to the interval of length $\pi$, the sine and its second derivative vanish at both sides. Applying $\Delta$ twice gives $\sin(nx)(D_y^2-n^2)^2Y$, so the height equation is homogeneous with repeated roots $\pm n$.
- [Carathéodory solutions of linear systems with locally integrable inputs](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/caratheodory-solutions-of-linear-systems-with-locally-integrable-inputs.md): the homogeneous constant-coefficient first-order system for $(Y,Y^{\prime},Y^{\prime\prime},Y^{(3)})$ has unique solutions for arbitrary initial values. Four independent solutions of the scalar equation are $\cosh(ny),\sinh(ny),y\cosh(ny),y\sinh(ny)$, obtained from $e^{\pm ny},ye^{\pm ny}$. The first two terms of the displayed profile match the two traces at zero. The two remaining shapes have both traces zero and are independent (their leading powers are respectively cubic and quadratic). Thus $P,Q$ exhaust all remaining freedom.
- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): apply $D_y^2-n^2$ to the two remaining shapes: the results are $-2n^2\sinh(ny)$ and $2n\cosh(ny)$. Consequently the last row of the system enforces $Y^{\prime\prime}(b)-n^2Y(b)=k$ after the first row sets $Y(b)=C$. Expanding the determinant and using $\cosh^2z-\sinh^2z=1$ gives the stated value. Since $\sinh z\cosh z-z$ is zero at zero and has derivative $2\sinh^2z$, it is strictly positive for $z>0$. The linear system therefore has exactly one solution.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=253), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 6.B, Example 6.B.2, printed pp. 243–244. Equations (6.B.12)–(6.B.15) specify the homogeneous biharmonic equation and exemplify the two pairs of horizontal traces. The repeated-root profile corrects the height equation and trigonometric terms in (6.B.16)–(6.B.18); the nonsingular trace matrix is a deduction for the displayed choice of boundary operators. See also Chapter 1, printed p. 4, for the plate model.
