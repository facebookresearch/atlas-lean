# Kraft's theorem: absolute continuity of Polya tree random measures

A Polya tree on the dyadic intervals with level-wise parameters a_m is almost surely absolutely continuous when the reciprocals 1/a_m are summable.

**Theorem (Kraft).** Let $\{B_\varepsilon\}$ be the dyadic partitions of $[0,1)$, $B_{\varepsilon_1\cdots\varepsilon_m}=[k2^{-m},(k+1)2^{-m})$ with $k=\sum_j\varepsilon_j2^{m-j}$, and let $P\sim\mathrm{PT}(\{B_\varepsilon\},\{\alpha_\varepsilon\})$ with $\alpha_\varepsilon=a_m>0$ whenever $\varepsilon$ has length $m$, so that $EP$ is Lebesgue measure $\lambda$. If

$$
\sum_{m=1}^{\infty}\frac{1}{a_m}<\infty,
$$

then $P\ll\lambda$ almost surely, and the density $dP/d\lambda$ is the almost-sure and $L^1(\lambda)$ limit of the martingale $2^mP(B_{\varepsilon_1\cdots\varepsilon_m(x)})$, where $\varepsilon_1\cdots\varepsilon_m(x)$ is the level-$m$ dyadic interval containing $x$. If instead $(a_m)$ is bounded, $P$ is almost surely singular with respect to $\lambda$.

The choice $a_m=m^2$ satisfies the summability condition, while the Dirichlet process ($a_m=a\,2^{-m}$) gives singular, indeed discrete, random measures.

## Expansion

Express $2^mP(B_\varepsilon)$ as a product of independent factors $2Y$ or $2(1-Y)$ along the dyadic path of $x$, each with mean one. Show the product is a nonnegative martingale in $m$ for each fixed $x$ and bound its second moment by $\prod_m(1+1/(2a_m+1))$, finite under the summability condition, giving uniform integrability and $L^1$ convergence. Identify the limit with $dP/d\lambda$ by Lebesgue's differentiation theorem; for bounded $a_m$, prove singularity by Kakutani's dichotomy for infinite products.

## Depends on

- [Polya tree priors: conjugacy and predictive distribution](polya-tree-conjugacy-and-predictive.md)

## Proof depends on

- [Polya tree priors: conjugacy and predictive distribution](polya-tree-conjugacy-and-predictive.md)

## Sources

- C. H. Kraft, *A class of distribution function processes which have derivatives*, Journal of Applied Probability 1(2) (1964), 385–388, <https://doi.org/10.2307/3211867>.
- T. S. Ferguson, *Prior distributions on spaces of probability measures*, Annals of Statistics 2(4) (1974), 615–629, Section 3, <https://doi.org/10.1214/aos/1176342752>.
