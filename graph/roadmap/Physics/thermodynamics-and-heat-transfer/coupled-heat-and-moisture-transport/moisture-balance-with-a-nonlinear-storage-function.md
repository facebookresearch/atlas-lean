# Moisture balance with a nonlinear storage function

Let $I\subseteq\mathbb R$ be an interval, for example a range of relative humidities. Let the *moisture storage function* $w\in C^1(I)$ satisfy $w'>0$ and let the transport coefficient $D\in C(I)$ satisfy $D>0$. In a layer $0\le x\le L$ of thickness $L>0$ at constant temperature let $\varphi:[0,L]\times J\to I$, with a time interval $J$ of positive length, satisfy

$$
\partial_tw(\varphi)=-\partial_xj,\qquad j=-D(\varphi)\,\partial_x\varphi,
$$

where $\varphi$, $\partial_t\varphi$, $\partial_x\varphi$ and $\partial_xj$ are continuous on $[0,L]\times J$.

1. The stored moisture changes by the flux through the surfaces: for every $t$ in the interior of $J$, $\frac{d}{dt}\int_0^Lw(\varphi)\,dx=j(0,t)-j(L,t)$.
2. Let $\Psi$ be an antiderivative of $D$. For given $\varphi_0,\varphi_L\in I$ there is exactly one steady state with $\varphi(0)=\varphi_0$ and $\varphi(L)=\varphi_L$. For it $\Psi(\varphi(x))$ is an affine function of $x$, and the flux is

    $$
    j=\frac{\Psi(\varphi_0)-\Psi(\varphi_L)}L .
    $$

    It does not depend on the storage function $w$.
3. Let $\varphi_*\in I$ and $e(\varphi)=\int_{\varphi_*}^{\varphi}(s-\varphi_*)\,w'(s)\,ds$, where the integral is oriented, so $\int_{\varphi_*}^{\varphi}=-\int_{\varphi}^{\varphi_*}$ for $\varphi<\varphi_*$. Then $e\ge0$, with equality only for $\varphi=\varphi_*$. If at each of the two surfaces either $j=0$ or $\varphi=\varphi_*$ for all $t$, then for every $t$ in the interior of $J$

    $$
    \frac{d}{dt}\int_0^Le(\varphi)\,dx=-\int_0^LD(\varphi)\,(\partial_x\varphi)^2\,dx\le0 .
    $$

For a linear storage function $w(\varphi)=C\varphi$ we have $e(\varphi)=\frac C2(\varphi-\varphi_*)^2$, the density of the quadratic functional of the [passive linear model](storage-functional-of-a-passive-heat-moisture-model.md). Hysteresis, where the stored moisture depends on the history of $\varphi$, and the coupling with a changing temperature are not covered.

## Depends on

- [Partial derivative along a coordinate axis](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)

## Proof depends on

- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md), on compact subintervals of $J$
- [Derivative of an interval integral at the upper endpoint](../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md), for $\Psi'=D$ and $e'(\varphi)=(\varphi-\varphi_*)w'(\varphi)$
- Integration by parts for continuously differentiable functions on an interval (Mathlib, `intervalIntegral.integral_mul_deriv_eq_deriv_mul`), for item 3
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md), for the inverse of $\Psi$ and the constant flux

## Expansion

A source check compares the equation with the moisture balance of the cited report, in particular the driving potentials of the vapour and the liquid flux. An expansion adds the heat balance with latent heat.

## Sources

- H. M. Künzel, *Simultaneous Heat and Moisture Transport in Building Components*, Fraunhofer IRB, 1995 (not read; unverified), for moisture storage functions in building materials, as background.

The statements for this model and their proofs are derived here.
