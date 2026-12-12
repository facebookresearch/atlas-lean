# Bahadur representation of sample quantiles

A sample quantile equals the population quantile plus a linear term in the empirical distribution function at that quantile, up to a remainder of almost-sure order $n^{-3/4}(\log n)^{3/4}$.

**Theorem (Bahadur representation).** Let $X_1, X_2, \dots$ be i.i.d. with distribution function $F$, let $0 < p < 1$ and let $\xi_p$ satisfy $F(\xi_p) = p$. Assume $F$ is twice differentiable in a neighbourhood of $\xi_p$ with $F'(\xi_p) = f(\xi_p) > 0$ and $F''$ bounded there. Let $\mathbb{F}_n$ be the empirical distribution function and $\hat\xi_{p,n} = \inf\{x : \mathbb{F}_n(x) \ge p\}$ the sample $p$-quantile. Then

$$
\hat\xi_{p,n} = \xi_p + \frac{p - \mathbb{F}_n(\xi_p)}{f(\xi_p)} + R_n, \qquad R_n = O\bigl(n^{-3/4} (\log n)^{3/4}\bigr) \text{ almost surely}.
$$

In particular $\sqrt{n}(\hat\xi_{p,n} - \xi_p) \rightsquigarrow N\bigl(0, p(1-p)/f(\xi_p)^2\bigr)$.

## Expansion

The node reduces to three lemmas: almost-sure consistency $|\hat\xi_{p,n} - \xi_p| = O(\sqrt{\log n / n})$ from a Bernstein–Hoeffding bound for $\mathbb{F}_n$; a uniform oscillation bound $\sup_{|x-\xi_p| \le a_n} |(\mathbb{F}_n - F)(x) - (\mathbb{F}_n - F)(\xi_p)| = O(n^{-3/4}(\log n)^{3/4})$ a.s. with $a_n \asymp \sqrt{\log n/n}$, proved by a grid and Bernstein's inequality with Borel–Cantelli; and a Taylor expansion of $F$ at $\xi_p$. Combining $\mathbb{F}_n(\hat\xi_{p,n}) = p + O(1/n)$ with these gives the representation; the central limit statement follows from the de Moivre–Laplace theorem.

## Depends on

- [Glivenko–Cantelli theorem](../../nonparametric-survival/glivenko-cantelli-theorem/glivenko-cantelli.md)

## Proof depends on

- [Glivenko–Cantelli theorem](../../nonparametric-survival/glivenko-cantelli-theorem/glivenko-cantelli.md)

## Sources

- R. R. Bahadur, "A note on quantiles in large samples", *The Annals of Mathematical Statistics*, 1966, Theorem 1, <https://doi.org/10.1214/aoms/1177699450>.
- R. J. Serfling, "Approximation Theorems of Mathematical Statistics", *Wiley*, 1980, Section 2.5, Theorem 2.5.1, <https://doi.org/10.1002/9780470316481>.
