# The energy and momentum densities of a line wave are themselves waves

Let $u(x,t)$ be a real $C^3$ solution of $u_{tt}=c^2u_{xx}$ on the plane, with $c>0$. Define the energy density $e=(u_t^2+c^2u_x^2)/2$ and the signed momentum density $p=c u_tu_x$. Then

$$
e_t=c p_x,\qquad p_t=c e_x,\qquad e_{tt}=c^2 e_{xx},\qquad p_{tt}=c^2 p_{xx}.
$$

More precisely, the nonnegative quantity $e+p=(u_t+c u_x)^2/2$ travels to the left at speed $c$, while $e-p=(u_t-c u_x)^2/2$ travels to the right. Thus $|p|\le e$ pointwise, with equality precisely where one of the two travelling quantities vanishes. No spatial integral or finite-total-energy hypothesis is required.

## Depends on

- [A real function of t and x as a one-component vector field](scalar-wave-field.md): the real scalar field has one spatial coordinate; here the arguments are written in position–time order.
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): three continuous derivatives of $u$ suffice to differentiate the quadratic densities twice.

## Proof depends on

- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../../Analysis/real-functions/multivariable-calculus/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md): differentiate $e$ in time and substitute $u_{tt}=c^2u_{xx}$. This gives $e_t=c^2(u_tu_{xx}+u_xu_{tx})=c p_x$. Similarly $p_t=c(u_{tt}u_x+u_tu_{xt})=c e_x$. Differentiating again and exchanging mixed partials of the $C^2$ densities gives both second-order equations.
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md): adding the two first-order equations gives $(\partial_t-c\partial_x)(e+p)=0$ and subtracting gives $(\partial_t+c\partial_x)(e-p)=0$. By the chain rule the former is constant on $x+ct=\text{constant}$ and the latter on $x-ct=\text{constant}$: the derivative of the restriction to each such line is zero. Expanding the squares gives the displayed directional formulas and the equality test. With the stated sign of $p$, it is $-cp$ that is the usual flux in the balance $e_t+(-cp)_x=0$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=62), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). The first-order balances and the fact that each density obeys the wave equation are posed as an exercise in the Problems to §2.3, Problem 12(a,b), (2.3.25), printed p. 52. The directional squares and pointwise inequality follow by adding and subtracting these balances.
