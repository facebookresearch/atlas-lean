# Free Poisson law and the Marchenko–Pastur correspondence

The free Poisson limit of $N$-fold free convolutions $((1 - \lambda/N)\delta_0 + (\lambda/N)\delta_\alpha)^{\boxplus N}$ has constant free cumulants $\kappa_n = \lambda \alpha^n$, $R$-transform $\frac{\lambda \alpha}{1 - \alpha w}$, and coincides with the Marchenko–Pastur law.

Fix rate $\lambda > 0$ and jump size $\alpha > 0$. For integers $N > \lambda$, consider the two-point probability measure $\mu_N = (1 - \lambda/N)\delta_0 + (\lambda/N)\delta_\alpha$ and its $N$-fold free additive convolution $\mu_N^{\boxplus N}$. As $N \to \infty$, $\mu_N^{\boxplus N}$ converges weakly to the **free Poisson distribution** $\pi_{\lambda, \alpha}$ characterized by:

1. **Free cumulants and $R$-transform:** $\kappa_n(\pi_{\lambda, \alpha}) = \lambda \alpha^n$ for all $n \ge 1$, and

    $$
    R_{\pi_{\lambda, \alpha}}(w) = \frac{\lambda \alpha}{1 - \alpha w} \qquad (|w| < \alpha^{-1}).
    $$

2. **Exact Marchenko–Pastur identification:** setting $\alpha = c$ and $\lambda = 1/c$ ($c > 0$), $\pi_{1/c, c}$ equals the Marchenko–Pastur distribution $\mu_c$ with aspect ratio $c$. In particular, for $\lambda = \alpha = 1$, $\pi_{1, 1}$ is the pushforward of the standard semicircle law $\sigma$ under $x \mapsto x^2$.

## Depends on

- [Free cumulants of a moment sequence](../free-cumulant.md)
- [Marchenko–Pastur distribution and its Stieltjes transform](../../random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/marchenko-pastur-distribution.md)
- [Free additive convolution and additivity of the analytic $R$-transform](free-additive-convolution-and-r-transform-additivity.md)

## Proof depends on

- [Free cumulants of a moment sequence](../free-cumulant.md)
- [The free cumulants of the semicircle law](../free-cumulant-semicircle.md)
- [The R-transform of the semicircle law is $z$](../r-transform-semicircle.md)
- [Marchenko–Pastur distribution and its Stieltjes transform](../../random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/marchenko-pastur-distribution.md)
- [Free additive convolution and additivity of the analytic $R$-transform](free-additive-convolution-and-r-transform-additivity.md)

## Sources

- A. Nica and R. Speicher, *Lectures on the Combinatorics of Free Probability*, London Mathematical Society Lecture Note Series 335, Cambridge University Press (2006), [Cambridge University Press](https://doi.org/10.1017/CBO9780511735127), Lecture 12, Proposition 12.11 and Proposition 12.13 (pp. 203–206).
- J. A. Mingo and R. Speicher, *Free Probability and Random Matrices*, Fields Institute Monographs 35, Springer (2017), [Springer](https://link.springer.com/book/10.1007/978-1-4939-6942-5), Chapter 2, Section 2.4.
