# Attainment by the explicit detuned Fourier-odd functional

For real central charge $c\ge40$, put $c'=c-1$, $x_*=\operatorname{arsinh}(1)/\pi$ and $\xi_*=x_*^2/3$.
Write $N$ for the [site count](strip-potential-and-zero-law.md) and $\chi_2$ for the first retained site, with $c'N(\chi_2)=7/4$.
Let $h_0$ be the [input to the detuned functional](explicit-attaining-functional.md) in the variable $t$ and $\widehat h_0$ its [planar radial Fourier transform](radial-j0-transform.md).
Use $\overline{\mathcal A}$ for the [class of Fourier-odd radial functionals](functional-class.md), $g_{\mathrm{vac}}$ for the [vacuum action](cardy-vacuum-action.md) of $g$, and $T_V(c)$ for the [infimum of feasible thresholds](best-gap-certificate.md).

There is a charge cutoff $c_0^{\mathrm{att}}\ge40$, explicit in principle but not computed in the paper, such that for every $c\ge c_0^{\mathrm{att}}$ the [specific quantile-product function](explicit-attaining-functional.md) $g=(h_0-\widehat h_0)/2$ lies in $\overline{\mathcal A}$, has $g_{\mathrm{vac}}>0$, and satisfies $g(t)>0$ for **every** $t\ge t_\star+1$. Here $t_\star=c'\chi_2^2/3$ and

$$
t_\star=\xi_*c'+A_1(c')^{1/3}\bigl(1+O((c')^{-2/3})\bigr),\qquad
A_1=\frac23 x_*\kappa_{\mathrm{tip}}^{-2/3}\left(\frac74\right)^{2/3},\qquad
\kappa_{\mathrm{tip}}=\frac{4\,2^{3/4}}{9\sqrt\pi}.
$$

In particular $T_V(c)\le\xi_*c'+A_1(c')^{1/3}+O(1)$. The coefficient $A_1$ is about $0.483$; the formula, not the rounded decimal, is the coefficient of the stated bound. For each such $c$ there is a finite $C(c)$ such that at $t=c'x^2/3$ with $x\ge0$,

$$
|g(t)|\le C(c)e^{-c'L(x)}e^{-\pi x},\qquad L(x)=2\pi|x|/3.
$$

Both $h_0$ and its transform have faster decay than the inverse Cardy weight. This theorem gives a feasible cutoff, not a minimizing finite-$c$ functional or a sharp subleading constant. The paper's proof uses interval arithmetic for finitely many one-variable inequalities that are independent of $c$.

## Depends on

- [Exact detuned functional and threshold](explicit-attaining-functional.md)
- [Extremal potential and tip constants](strip-potential-and-zero-law.md)
- [Feasibility in the radial class](functional-class.md)
- [Best gap certificate](best-gap-certificate.md)
- [Planar radial Fourier transform](radial-j0-transform.md)
- [Cardy weight](cardy-weight-2.md)
- [Vacuum action](cardy-vacuum-action.md)

## Proof depends on

- [Taylor's theorem with the Lagrange remainder](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)
- [Local uniform convergence of products with summable deviations](../../../Analysis/sequences-and-series/convergence/uniform-convergence/local-uniform-convergence-of-products-near-one/a-summable-majorant-for-the-deviations-of-factor.md)
- [An absolutely convergent product can vanish only at a zero factor](../../../Analysis/complex-analysis/infinite-products-of-complex-numbers/a-zero-limit-requires-a-zero-factor.md)
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Normalized central binomial coefficients are at most one](../../../Analysis/sequences-and-series/trigonometric-and-harmonic-series/arcsine-series-and-central-binomial-sums/central-binomial-coeff-le-one.md)
- [Positivity of the Cardy weight on the open half-line](cardy-weight-laplace-transforms.md)
- [Integrability of the scaled gamma integrand](../../../Probability/distributions/continuous/gamma-and-chi-square-laws/gamma-distribution/gamma-moments/integrable-on-rpow-mul-exp-neg-mul-ioi.md)
- [Integration in planar polar coordinates](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/integration-in-planar-polar-coordinates/the-radial-factor-in-the-plane-integral.md)
- [Dominated convergence along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Fourier inversion formula](../../../Analysis/harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)

## Expansion

The remaining large-charge estimates are the displayed decay bound for $g$, the strict comparison $\widehat h_0(t)/h_0(t)<1$ for every $t\ge t_\star+1$, and strict positivity of the vacuum second difference. The finite, charge-independent inequalities in Appendix H need interval enclosures with error bounds and control at singular endpoints.

## Sources

- Claude (Anthropic), *The spinless modular bootstrap at large central charge*, version 1 (November 2026), [Theorem 5 and (7.5), p. 39](https://hexagonmath.org/pdf/2611.00174v1#page=39).
- Claude (Anthropic), *The spinless modular bootstrap at large central charge*, version 1 (November 2026), [tip coefficient (6.22), p. 34](https://hexagonmath.org/pdf/2611.00174v1#page=34).
- Claude (Anthropic), *The spinless modular bootstrap at large central charge*, version 1 (November 2026), [Appendix H.1, interval certificates, p. 120](https://hexagonmath.org/pdf/2611.00174v1#page=120).
