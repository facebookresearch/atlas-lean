# Error and mean passage time of a one-sided likelihood-ratio test

Let $X_1,X_2,\ldots$ be i.i.d. with density $f_0$ under $\mathbb P_\infty$ and i.i.d. with density $f_1$ under $\mathbb P_1$. For the common reference measure $\mu$, assume

$$
0<K=\int f_1\log(f_1/f_0)\,d\mu<\infty.
$$

Write $Z_i=\log(f_1(X_i)/f_0(X_i))$, with $\log 0=-\infty$ and arbitrary values on common null sets. For $\gamma>1$, the one-sided sequential probability ratio test stops at

$$
\tau_\gamma=\inf\left\{n\ge 1:\sum_{i=1}^n Z_i\ge\log\gamma\right\},\qquad \inf\varnothing=\infty.
$$

Its probability of ever stopping under the no-change law satisfies $\mathbb P_\infty(\tau_\gamma<\infty)\le 1/\gamma$. Under the all-changed law, the log-likelihood increments have mean $K$ and

$$
\mathbb E_1\tau_\gamma\sim \frac{\log\gamma}{K}\qquad(\gamma\to\infty).
$$

## Depends on

- [Filtration of the first $n$ observations](../../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/observation-filtration.md)
- [Law of the observations with a change point](../../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/change-point-law.md)

## Proof depends on

- [Change of measure on the first $n$ observations, for laws with densities](../../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/infinite-pi-apply-eq-set-lintegral-prod-2.md)
- [Wald's equation](../../../../martingales/wald-s-equations/wald-s-equation/wald-equation.md)

## Sources

- J. Bartroff and A. G. Tartakovsky, *Beyond boundaries: Gary Lorden's groundbreaking contributions to sequential analysis*, [arXiv:2403.18782v2](https://arxiv.org/abs/2403.18782v2) (2024), §3, (52) and the paragraph immediately after Theorem 6, pp. 29 and 31, with $\alpha=1/\gamma$. Their $\mathbb E_0$ is the all-changed expectation $\mathbb E_1$ here.
