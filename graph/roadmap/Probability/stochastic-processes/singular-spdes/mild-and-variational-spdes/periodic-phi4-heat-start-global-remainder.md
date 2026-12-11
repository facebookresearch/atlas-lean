# Global periodic remainder with the initial datum in the heat part

On the square torus of side $M>0$ use the heat semigroup $P_t=e^{t\Delta}$. Use $\widetilde B^{s,M}_r=\widetilde B^{s,M}_{r,\infty}$ for the completion of smooth $M$-periodic functions in the dyadic norm of (4.4), taking the $L^r$ norm on one period square with unnormalized Lebesgue measure. For $T>0$ let $A=(A_1,A_2,A_3)$ have values in $\widetilde B^{-\alpha,M}_\infty$, with $A_1$ continuous on $[0,T]$ and $A_2,A_3$ continuous on $(0,T]$. Assume

$$
\sup_{0<t\le T}\max\{\|A_1(t)\|,\ t^{\alpha'}\|A_2(t)\|,\ t^{2\alpha'}\|A_3(t)\|\}<\infty ,
$$

where these three norms are in $\widetilde B^{-\alpha,M}_\infty$. For $1<\beta<2$, for $0<\alpha<\alpha'$ with $\alpha'$ sufficiently small in terms of $\beta$, $a\in\mathbb R$, and $Y_0\in\widetilde B^{\beta,M}_\infty$, there is exactly one $Y\in C([0,T],\widetilde B^{\beta,M}_\infty)$ satisfying

$$
Y(t)=P_tY_0+\int_0^t P_{t-s}\bigl(-Y(s)^3-3Y(s)^2A_1(s)-3Y(s)A_2(s)-A_3(s)+a(Y(s)+A_1(s))\bigr)\,ds.
$$

For the periodic approximations to the planar equation, $Y_0=0$ and $A=(Z_M^{[1]},Z_M^{[2]},Z_M^{[3]})$ uses the heat part initialized by the periodized datum. This is the periodic existence theorem used in the planar construction, not the separate unit-torus assertion with a rough initial condition in the remainder.

## Depends on

- [Littlewood–Paley dyadic blocks and Besov–Hölder spaces](../paracontrolled-distributions/littlewood-paley-decomposition-and-besov-spaces.md) (periodic norm specified here)
- [Planar Wick data and convergence of periodic approximations](plane-phi4-weighted-wick-enhancement.md) (the unnamed deterministic tuple above and its stochastic realization in the planar construction)

## Proof depends on

- [Fixed points of maps contracting on a complete invariant set](../../../../Analysis/fixed-point-theory/banach-contraction-principle/exists-fixed-point-in-complete-invariant-set.md)
- [Besov dual pairing on the torus](periodic-besov-dual-pairing.md) (the periodic pairing used in the energy estimate)

## Expansion

State the short-time theorem with time depending on an $L^p$ bound on $Y_0$, under (6.6), and the periodic energy estimate of Theorem 6.3 under (6.10). Record precisely how the weighted coefficients enter the integrable forcing $s^{-\alpha'(p+2)}$. Use those inputs to continue the short-time solution on $[0,T]$. This bound may depend on $Y_0$; it is not the estimate of Proposition 3.7 in Tsatsoulis–Weber.

## Sources

- J.-C. Mourrat and H. Weber, *Global well-posedness of the dynamic $\Phi^4$ model in the plane*, Ann. Probab. 45 (2017), 2398–2476, [journal version](https://doi.org/10.1214/16-AOP1116), (4.4), p. 2427, (6.1)–(6.5) and Theorem 6.1, pp. 2444–2445; Theorems 6.2–6.3 and the proof of Theorem 6.1, pp. 2445–2455; Corollary 3, p. 2443, and the application with zero remainder initial data (8.1), p. 2467.
