# Size-bias coupling bound for normal approximation

For a nonnegative random variable coupled with its size-biased version, the standardized variable is close to normal in Wasserstein distance, with error controlled by the conditional variance and the second moment of the coupling increment.

**Theorem (Goldstein and Rinott).** Let $W\ge0$ be a random variable with mean $\mu>0$ and variance $\sigma^2>0$, and let $W^s$ be defined on the same probability space with the $W$-size-biased law, characterized by $E[Wf(W)]=\mu E[f(W^s)]$ for all bounded measurable $f$. Let $Y=(W-\mu)/\sigma$ and $Z\sim N(0,1)$. Then

$$
d_W\big(\mathcal L(Y),N(0,1)\big)\le\frac{\mu}{\sigma^2}\sqrt{\frac{2}{\pi}}\Big(\operatorname{Var}E[W^s-W\mid W]\Big)^{1/2}+\frac{\mu}{\sigma^3}E\big(W^s-W\big)^2 .
$$

If $|W^s-W|\le A$ almost surely, a Kolmogorov-distance bound of the same order in $\mu A^2/\sigma^3$ and $\mu\sigma^{-2}(\operatorname{Var}E[W^s-W\mid W])^{1/2}$ holds.

## Expansion

Writing $E[Yf(Y)]=(\mu/\sigma)E[f((W^s-\mu)/\sigma)-f(Y)]$ via the size-bias identity and Taylor-expanding to second order converts the Stein discrepancy into a term involving $E[f'(Y)(\mu/\sigma^2)E[W^s-W\mid W]]$, whose mean is $1$ by the variance identity $\mu E[W^s-W]=\sigma^2$, plus a remainder bounded by $\|f''\|_\infty\mu E(W^s-W)^2/(2\sigma^3)$. Pages needed: the size-biased distribution and the existence of size-bias couplings for sums of nonnegative variables.

## Depends on

- [Stein's method Wasserstein bound for sums of independent variables](stein-wasserstein-bound-for-independent-sums.md)

## Proof depends on

- [Stein's method Wasserstein bound for sums of independent variables](stein-wasserstein-bound-for-independent-sums.md)

## Sources

- L. Goldstein and Y. Rinott, Multivariate normal approximations by Stein's method and size bias couplings, Journal of Applied Probability 33(1) (1996), 1-17, main theorem, <https://doi.org/10.1017/s0021900200103675>
- L. H. Y. Chen, L. Goldstein and Q.-M. Shao, Normal Approximation by Stein's Method, Probability and Its Applications, Springer (2011), Chapter 4 (L1 Bounds) and Chapter 5 (L-infinity by Bounded Couplings), <https://doi.org/10.1007/978-3-642-15007-4>
