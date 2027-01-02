# Ingster's minimax rate for nonparametric hypothesis testing

Testing whether a signal in Gaussian white noise is zero against smooth alternatives separated in $L^2$ is consistent when the ratio of the separation to $n^{-2s/(4s+1)}$ tends to infinity. This testing rate is faster than the estimation rate $n^{-s/(2s+1)}$.

**Theorem (Ingster).** Observe $dY(t) = f(t)\, dt + n^{-1/2} dW(t)$, $t \in [0,1]$, with standard Brownian motion $W$, and for $s > 0$, $L > 0$ let $\mathcal{F}_s(L)$ be the Sobolev ball of periodic functions with $\sum_{j} (1 + j^{2s}) |\langle f, \phi_j\rangle|^2 \le L^2$ in the Fourier basis $(\phi_j)$. For $\rho > 0$ consider testing $H_0 : f = 0$ against $H_1 : f \in \mathcal{F}_s(L)$, $\|f\|_2 \ge \rho$, and let $\gamma_n(\rho)$ be the minimal sum of type I error and maximal type II error over all tests. Then with $\rho_n^\ast = n^{-2s/(4s+1)}$,

$$
\gamma_n(\rho_n) \to 1 \ \text{ if } \ \rho_n/\rho_n^\ast \to 0, \qquad \gamma_n(\rho_n) \to 0 \ \text{ if } \ \rho_n/\rho_n^\ast \to \infty .
$$

The upper bound is achieved by a chi-square type test based on $\sum_{j \le J_n} (n y_j^2 - 1)$ with $J_n \asymp n^{2/(4s+1)}$.

## Expansion

The node splits into an upper bound and a lower bound. Upper bound: the centred quadratic statistic $T_n = \sum_{j \le J}(n y_j^2 - 1)/\sqrt{2J}$ is asymptotically $N(0,1)$ under $H_0$ and has mean $n\sum_{j\le J}\theta_j^2/\sqrt{2J}$ under $H_1$, while the bias from truncation is at most $L^2 J^{-2s}$; balancing gives $J \asymp n^{2/(4s+1)}$. Lower bound: a mixture of alternatives $\sum_{j \le J}\epsilon_j a\phi_j$ with independent Rademacher signs $\epsilon_j$ and $a=\rho_n/\sqrt J$, whose likelihood ratio has second moment $\prod_j \cosh(n a^2) \le e^{J n^2 a^4/2}$, so the chi-square divergence to the null vanishes when $\rho_n \ll \rho_n^\ast$; Le Cam's convex-hull argument converts this into the testing lower bound.

## Depends on

- [Le Cam's two-point bound](../../statistical-estimation/minimax-lower-bounds/lecam-two-point.md)

## Proof depends on

- [Le Cam's two-point bound](../../statistical-estimation/minimax-lower-bounds/lecam-two-point.md)
- [Le Cam's convex-hull minimax lower bound](le-cam-convex-hull-lower-bound.md)

## Sources

- Yu. I. Ingster and I. A. Suslina, "Nonparametric Goodness-of-Fit Testing Under Gaussian Models", *Springer*, 2003, Chapter 3, <https://doi.org/10.1007/978-0-387-21580-8>.
