# Riemann invariants for isentropic gas flow

Consider plane flow without viscosity, heat transfer or body forces. On an open set of positions $x$ and times $t$ let the velocity $u$ and density $\rho$ be $C^1$, with $\rho$ taking values in an open interval $I\subseteq(0,\infty)$. At fixed entropy let the pressure law $p:I\to\mathbb R$ be $C^1$ with $p'>0$. Suppose

$$
\rho_t+(\rho u)_x=0,\qquad u_t+u u_x=-\frac{1}{\rho}\,\partial_x p(\rho).
$$

Fix a reference density $\rho_0\in I$. At density $r\in I$ write the sound speed as $c(r)=\sqrt{p'(r)}$ and set

$$
Q(r)=\int_{\rho_0}^{r}\frac{c(s)}{s}\,ds,\qquad J_\pm=u\pm Q(\rho).
$$

For each choice of sign, $J_\pm(x(t),t)$ is constant along every $C^1$ characteristic in the region, that is, on any time interval where

$$
\frac{dx}{dt}=u(x(t),t)\pm c(\rho(x(t),t))
$$

with that same sign.

## Depends on

- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Partial derivative along a coordinate axis](../../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)

## Proof depends on

- [Derivative of an interval integral at the upper endpoint](../../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)
- [Chain rule for Jacobian matrices](../../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md)
- [Zero derivative within a closed interval gives a constant function](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-of-has-deriv-within-at-zero.md)

## Sources

- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb), 6th ed. (1932), Dover printing (1945), Art. 282, (1)–(8), p. 482. Here $Q$ is Lamb’s $\omega$ and $J_-$ reverses the sign of $\omega-u$.
- D. Tong, [*Fluid Mechanics*](https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf), Cambridge lecture notes, PDF dated 10 June 2026, §§4.5–4.5.1, (4.78)–(4.85) and the argument following (4.85), pp. 158–161. The regularity and positive sound speed make the classical calculation explicit.
