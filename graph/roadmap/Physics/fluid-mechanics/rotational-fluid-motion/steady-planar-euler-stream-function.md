# Streamline labels and vorticity in steady planar Euler flow

Let $U=(u,v)$ be a steady $C^1$ velocity on an open subset of $\mathbb R^2$ with coordinates $(x,y)$. Consider an inviscid liquid of constant density $\rho>0$, with differentiable pressure $p$ and differentiable potential $\Phi$ for the body force per unit mass. With $\nabla=(\partial_x,\partial_y)$, assume the classical planar Euler equations

$$
(U\cdot\nabla)U=-\rho^{-1}\nabla p-\nabla\Phi,\qquad
\partial_x u+\partial_y v=0 .
$$

Write $\omega=\partial_x v-\partial_y u$ for scalar vorticity. Then $\omega$ is constant along each streamline (an integral curve of $U$).

On a patch admitting a single-valued $C^2$ stream function $\psi$, use Lamb's sign convention:

$$
u=-\partial_y\psi,\qquad v=\partial_x\psi .
$$

On any patch where the values of $\psi$ label individual streamlines, there is a function $F$ on the range of $\psi$ such that

$$
\omega=F(\psi),\qquad \partial_x^2\psi+\partial_y^2\psi=F(\psi).
$$

Here each nonempty level in the patch is one streamline; the assertion does not identify the vorticities on separate streamlines with the same label.

## Depends on

None.

## Proof depends on

- [Constancy from a zero derivative on a closed interval](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md)
- [Inverse function theorem](../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md)
- [Mean-value bound for a continuously differentiable Banach-valued path](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/directional-derivatives-on-banach-spaces/mean-value-bound-for-a-continuously-differentiable-path.md)
- [Derivative of an interval integral at the upper endpoint](../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)
- [Parameter derivative of a fixed-interval integral](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)

## Remarks

The source's claims beyond the statement above. For the evolution law compare the [incompressible vorticity equation](vorticity-equation-of-an-ideal-incompressible-fluid.md) (Art. 146 (4), p. 205). Lamb gives the quadratic example $\psi=(Ax^2+2Bxy+Cy^2)/2$, with real constants $A,B,C$ and uniform angular velocity $(A+C)/2$ (Art. 165 (6), p. 245). For $F(\psi)=-k^2\psi$ with constant real $k$, the equation in polar coordinates $r>0,\theta$ becomes $\psi_{rr}+r^{-1}\psi_r+r^{-2}\psi_{\theta\theta}+k^2\psi=0$ (Art. 165 (7), p. 245). For the irrotational case compare the [complex velocity potential](complex-velocity-potential-for-planar-irrotational-flow.md), which uses the opposite sign for the stream function (Art. 59 (2)–(6), p. 63).

## Sources

- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb), 6th ed. (1932), Dover printing (1945), Art. 6 (2), p. 4; Art. 10 (1), p. 8; Art. 59 (1)–(6), pp. 62–63; Art. 146 (4)–(6), p. 205; Art. 165 (1)–(7), pp. 243–245.
