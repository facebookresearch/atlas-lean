# The energy and momentum densities of a line wave are themselves waves

Let $u(x,t)$ be a real $C^3$ solution of $u_{tt}=c^2u_{xx}$ on the plane, with $c>0$. Define the energy density $e=(u_t^2+c^2u_x^2)/2$ and the signed momentum density $p=c u_tu_x$. Then

$$
e_t=c p_x,\qquad p_t=c e_x,\qquad e_{tt}=c^2 e_{xx},\qquad p_{tt}=c^2 p_{xx}.
$$

No spatial integral or finite-total-energy hypothesis is required.

## Depends on

- [Partial derivative along a coordinate axis](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md): $u_t$, $u_x$, $u_{tt}$, $u_{xx}$ and the derivatives of $e$ and $p$ are partial derivatives in the time and position coordinates.
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): three continuous derivatives of $u$ suffice to differentiate the quadratic densities twice.

## Proof depends on

- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md): differentiate $e$ in time and substitute $u_{tt}=c^2u_{xx}$. This gives $e_t=c^2(u_tu_{xx}+u_xu_{tx})=c p_x$. Similarly $p_t=c(u_{tt}u_x+u_tu_{xt})=c e_x$. Differentiating again and exchanging mixed partials of the $C^2$ densities gives both second-order equations.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=62), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). The first-order balances and the fact that each density obeys the wave equation are posed as an exercise in the Problems to §2.3, Problem 12(a,b), (2.3.25), printed p. 52. The $C^3$ regularity on the whole plane is this page's own choice.
