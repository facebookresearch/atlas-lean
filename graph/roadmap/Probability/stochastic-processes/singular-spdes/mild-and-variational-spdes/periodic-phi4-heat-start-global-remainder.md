# Global periodic remainder with the initial datum in the heat part

On the square torus of side $M>0$ use the heat semigroup $P_t=e^{t\Delta}$. Use $\widetilde B^{s,M}_r=\widetilde B^{s,M}_{r,\infty}$ for the completion of smooth $M$-periodic functions in the dyadic norm of (4.4), taking the spatial $L^r$ norm with Lebesgue measure on $[-M/2,M/2)^2$ (not divided by $M^2$). For finite $r$ it is the $r$-th root of the integral of the absolute $r$-th power; for $r=\infty$ it is the essential supremum. For $T>0$ let $A=(A_1,A_2,A_3)$ have values in $\widetilde B^{-\alpha,M}_\infty$, with $A_1$ continuous on $[0,T]$ and $A_2,A_3$ continuous on $(0,T]$. Assume

$$
\sup_{0<t\le T}\max\{\|A_1(t)\|,\ t^{\alpha'}\|A_2(t)\|,\ t^{2\alpha'}\|A_3(t)\|\}<\infty ,
$$

where these three norms are in $\widetilde B^{-\alpha,M}_\infty$. For $1<\beta<2$, for $0<\alpha<\alpha'$ with $\alpha'$ sufficiently small in terms of $\beta$, $a\in\mathbb R$, and $Y_0\in\widetilde B^{\beta,M}_\infty$, there is exactly one $Y\in C([0,T],\widetilde B^{\beta,M}_\infty)$ satisfying

$$
Y(t)=P_tY_0+\int_0^t P_{t-s}\bigl(-Y(s)^3-3Y(s)^2A_1(s)-3Y(s)A_2(s)-A_3(s)+a(Y(s)+A_1(s))\bigr)\,ds.
$$

The products with $A_1,A_2,A_3$ use the periodic Besov extension of multiplication, with the flat period-square convention in §4.2. The time integral is the mild Duhamel integral in (6.4). This result takes a deterministic coefficient tuple; it does not require a noise or initial distribution in the linear heat equation.

## Depends on

- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Heat semigroup in Besov spaces](../paracontrolled-distributions/parabolic-schauder-estimates-in-besov-spaces.md) (semigroup notation and mild Duhamel integral)
- [Bony paraproduct and resonant product](../paracontrolled-distributions/bony-paraproduct-and-resonant-product-estimates.md) (interpretation of a positive-regularity function times a negative-regularity coefficient)
- [Littlewood–Paley dyadic blocks and Besov–Hölder spaces](../paracontrolled-distributions/littlewood-paley-decomposition-and-besov-spaces.md) (periodic norm specified here)

## Proof depends on

- [Comparison of $L^p$ seminorms on a finite measure space](../../../../MeasureTheory/lp-spaces/inclusions-between-lp-spaces/finite-measure-spaces/e-lp-norm-le-e-lp-norm-mul-rpow-measure-univ.md)
- [Fixed points of maps contracting on a complete invariant set](../../../../Analysis/fixed-point-theory/banach-contraction-principle/exists-fixed-point-in-complete-invariant-set.md)

## Expansion

State the short-time theorem with time depending on an $L^p$ bound on $Y_0$, under (6.6), and the periodic energy estimate of Theorem 6.3 under (6.10). Record the periodic pairing of Remark 22, p. 2449: the flat $L^2$ pairing on the period square of side $M$ extends to $\widetilde B^{-\alpha,M}_{\infty,\infty}\times\widetilde B^{\alpha,M}_{1,1}$, with no normalization by $M^2$. Record precisely how the weighted coefficients enter the integrable forcing $s^{-\alpha'(p+2)}$. Use those inputs to continue the short-time solution on $[0,T]$. This bound may depend on $Y_0$; it is not the estimate of Proposition 3.7 in Tsatsoulis–Weber.

## Sources

- J.-C. Mourrat and H. Weber, *Global well-posedness of the dynamic $\Phi^4$ model in the plane*, Ann. Probab. 45 (2017), 2398–2476, [journal version](https://doi.org/10.1214/16-AOP1116), Proposition 7, pp. 2419–2420, and §4.2/(4.4), pp. 2426–2427; (6.1)–(6.5) and Theorem 6.1, pp. 2444–2445; Theorems 6.2–6.3, Remark 22 (the flat periodic pairing), and the proof of Theorem 6.1, pp. 2445–2455; Corollary 3, p. 2443, and the application with zero remainder initial data (8.1), p. 2467.
