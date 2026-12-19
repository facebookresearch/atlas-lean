# Center and saddle test for scalar conservative motion

Consider $x'=y$, $y'=-f(x)$ with $f$ continuously differentiable near $a$. Suppose $f(a)=0$ and $f'(a)\ne0$. The Jacobian of the vector field at the equilibrium $(a,0)$ is

$$J=\begin{pmatrix}0&1\\-f'(a)&0\end{pmatrix}.$$

Its eigenvalues satisfy $\lambda^2+f'(a)=0$. If $f'(a)<0$, the eigenvalues are real and of opposite signs and the equilibrium is an unstable saddle. If $f'(a)>0$, the eigenvalues are purely imaginary and the equilibrium is a stable center: nearby nonstationary trajectories are closed orbits surrounding $(a,0)$.

## Depends on

- [Scalar conservative equation in the position–velocity plane](scalar-conservative-equation.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Jacobian matrix](../../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)
- [Eigenvalues of a linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md): the eigenvalues of the real Jacobian are taken over $\mathbb C$.
- [Is Saddle](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-saddle.md)
- [Is Stable](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-stable.md): stability concerns forward trajectory segments starting close to the equilibrium.
- [Is Periodic Orbit](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-periodic-orbit.md): the center assertion is local in the phase plane.

## Proof depends on

- [Trace–determinant classification of a planar linearization](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/linear-type-2.md): this determines the type of the linearization, not whether an arbitrary nonlinear equilibrium is a center.
- [Conservation of the energy function of a time-independent Lagrangian](../../particles-and-oscillations/noether-symmetries-and-conservation/energy-function-conservation.md): the invariant used here is $y^2/2+V(x)$, with $V'=f$.

## Expansion

Attach the local saddle classification and the closed-orbit argument for a simple equilibrium with $f'(a)>0$; Lebl, §8.2.2–4, pp. 357–362, gives the general classification but works out the energy curves for Example 8.2.4.

- Prove that if $V$ is an antiderivative of $f$ near $a$, then $\tfrac12y^2+V(x)$ is constant along every solution of $x'=y$, $y'=-f(x)$ near $(a,0)$ (Lebl, 2026, §8.2.4, p. 361).
- Prove that the trajectories near $(a,0)$ are mirrored across the $x$-axis: if $(x,y)$ lies on one, then $(x,-y)$ lies on a trajectory with the same value of $\tfrac12y^2+V(x)$ (Lebl, 2026, §8.2.4, p. 362).
- Prove that an almost linear isolated critical point of a planar autonomous system, one at which the Jacobian matrix is invertible, is a saddle and is unstable when the eigenvalues of its Jacobian matrix are real and of opposite signs (stated without proof in Lebl, 2026, §8.2.2, Table 8.1, p. 358).

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.12 (December 11, 2026), §8.2.4, pp. 361–362, final classification following Example 8.2.4; §8.2.2, Table 8.1, p. 358, and §8.2.3, pp. 359–360, for the distinction between a saddle and a linearized center.
