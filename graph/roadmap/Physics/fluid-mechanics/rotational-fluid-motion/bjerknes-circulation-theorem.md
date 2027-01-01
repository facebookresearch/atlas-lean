# Bjerknes's circulation theorem

In an inertial frame, write $u$, $p$ and $\rho>0$ for the velocity, pressure and density of a three-dimensional inviscid fluid. On an open fluid region over an open time interval $I$, take $C^1$ fields satisfying the momentum equation

$$
D_t u=-\nabla\Phi-\rho^{-1}\nabla p,
\qquad D_t=\partial_t+u\cdot\nabla ,
$$

where $D_t$ acts componentwise. The body force per unit mass is $-\nabla\Phi$, with $\Phi$ globally defined and $C^1$. No barotropic relation between $p$ and $\rho$ is required.

Let $C(t)$ be a closed material circuit parametrised by $x(a,t)$ in the fluid, $0\le a\le 1$, oriented by increasing $a$. The path follows the flow, $\partial_t x(a,t)=u(x(a,t),t)$, with matching endpoints $x(1,t)=x(0,t)$. Take $x$ continuous and piecewise $C^1$ in $a$ on a fixed finite subdivision, with $\partial_a x$ and its time derivative continuous jointly on each closed piece times $I$. There $\partial_t\partial_a x=\partial_a(u(x(a,t),t))$, using one-sided label derivatives at the ends of each piece.

Then the circulation $\Gamma(t)$ satisfies

$$
\Gamma(t)=\oint_{C(t)}u\cdot dx,\qquad
\frac{d\Gamma}{dt}=-\oint_{C(t)}\frac{1}{\rho}\,\nabla p\cdot dx .
$$

## Depends on

- [Spatial gradient](../../../Analysis/partial-differential-equations/singularity-formation-for-the-euler-equations/space-grad.md)
- [Material derivative of a scalar](../../thermodynamics-and-heat-transfer/linear-irreversible-transport-and-onsager/entropy-material-deriv.md)

## Proof depends on

- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Integral of an exact one-form along a piecewise differentiable path](../../../Analysis/real-functions/multivariable-calculus/path-independence/curve-integral-eq-sub-of-is-piecewise-c1.md)

## Remarks

The source's claims beyond the statement above. Suppose $C(t)$ traverses the boundary of a compact smooth oriented surface once in the induced orientation, with the entire surface inside the fluid. Lamb expresses the rate as the flux of $\nabla p\times\nabla(1/\rho)$ through the surface, when the fields are differentiable as required by Stokes's theorem (Art. 166a (2)–(3), p. 247; Art. 32 (4), p. 35). For constant density see [Kelvin's circulation theorem](kelvin-s-circulation-theorem.md) (Art. 33 (3), p. 36).

## Sources

- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb), 6th ed. (1932), Dover printing (1945), Arts. 5 (1) and 6 (2), pp. 3–4; Art. 32 (4), p. 35; Art. 33, line-element calculation before (2) and circulation law (3), p. 36; Art. 166a (1)–(3), p. 247.
