# Flow rate of a Bingham fluid in a circular tube

Let $R>0$ be the tube radius, $G>0$ the pressure drop per unit length,
$\tau_y\ge 0$ the yield stress, and $\mu_p>0$ the plastic viscosity.
Let the steady axial velocity $u\colon[0,R]\to\mathbb R$ satisfy
the hypotheses of the [Bingham velocity profile](bingham-velocity-profile.md),
including no slip at the wall and the Bingham law for shear stress
$\tau(r)=Gr/2$.

Define the volumetric flow rate $Q$ and the ratio $\xi$ of yield stress
to the limiting wall shear stress $GR/2$ by

$$
Q=2\pi\int_0^R u(r)\,r\,dr,\qquad \xi=\frac{2\tau_y}{GR}.
$$

Then

$$
Q=
\begin{cases}
\displaystyle\frac{\pi GR^4}{8\mu_p}
\left(1-\frac43\xi+\frac13\xi^4\right) & 0\le\xi<1,\\
0 & \xi\ge 1.
\end{cases}
$$

At $\tau_y=0$ this gives the Hagen–Poiseuille flow rate
$\pi GR^4/(8\mu_p)$. At $\xi=1$ the wall stress equals the yield
stress and the fluid is at rest.

## Depends on

- [Velocity profile and plug radius of a Bingham fluid in a circular tube](bingham-velocity-profile.md)
- [Lebesgue integral of a real function](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Bingham velocity profile](bingham-velocity-profile.md) for the plug and the yielded annulus
- [The interval integral of the product rule](../../../Analysis/real-functions/integration/integration-of-the-derivative-of-a-product/the-interval-integral-of-the-product-rule.md)
- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Mean velocity of Hagen–Poiseuille flow](pipe-mean-velocity-eq.md) for the zero-yield comparison

## Related topics

- [Mean velocity of Hagen–Poiseuille flow](pipe-mean-velocity-eq.md), the case $\tau_y=0$
- [Volumetric flow rate through a pipe](pipe-flow-rate.md)

## Expansion

First compare the formula with E. Buckingham, *On plastic flow through capillary tubes*, Proceedings of the American Society for Testing Materials 21 (1921) (not read; unverified).

Check the radial integral across the plug boundary, including the
coefficient of $\xi^4$, and verify the no-flow threshold separately
from the zero-yield limit.

## Sources

- The formula is known, see the Expansion; the form given here and its proof are derived here.
