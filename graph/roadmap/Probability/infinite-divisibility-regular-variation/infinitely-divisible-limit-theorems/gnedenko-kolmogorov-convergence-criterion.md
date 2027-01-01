# Gnedenko-Kolmogorov convergence criterion for infinitesimal arrays

Row sums of a negligible triangular array with independent entries in each row converge, after suitable deterministic centering, to the infinitely divisible law with triplet (b, sigma^2, nu) exactly when the positive and negative tail sums converge to the tails of nu and the truncated variances converge to sigma^2.

**Theorem (Gnedenko and Kolmogorov).** For each $n$ let $X_{n,1},\dots,X_{n,k_n}$ be independent (row-wise independent) real random variables forming a uniformly asymptotically negligible array, and let $\mu$ be the infinitely divisible law with Lévy-Khintchine triplet $(b,\sigma^2,\nu)$ with respect to the truncation level $1$, where $\nu(\{-1,1\})=0$. Then there are constants $a_n$ with $\sum_kX_{n,k}-a_n$ converging in distribution to $\mu$ if and only if

1. for every $x>0$ with $\nu(\{-x,x\})=0$,

$$
\sum_{k=1}^{k_n}P(X_{n,k}>x)\to\nu((x,\infty)),\qquad\sum_{k=1}^{k_n}P(X_{n,k}<-x)\to\nu((-\infty,-x));
$$

2. for $Y_{n,k}^{\varepsilon}=X_{n,k}\mathbf 1\{|X_{n,k}|\le\varepsilon\}$,

$$
\lim_{\varepsilon\downarrow0}\limsup_{n\to\infty}\sum_{k}\operatorname{Var}\big(Y_{n,k}^{\varepsilon}\big)=\lim_{\varepsilon\downarrow0}\liminf_{n\to\infty}\sum_{k}\operatorname{Var}\big(Y_{n,k}^{\varepsilon}\big)=\sigma^2 .
$$

In that case one may take $a_n=\sum_kE\big[X_{n,k}\mathbf 1\{|X_{n,k}|\le1\}\big]-b$.

## Expansion

Centre each entry by its truncated mean $\beta_{n,k}=E[X_{n,k}\mathbf 1\{|X_{n,k}|\le1\}]$, which tends to $0$ uniformly in $k$ by negligibility. The centred variables $\bar X_{n,k}=X_{n,k}-\beta_{n,k}$ satisfy $\sum_k|\bar\phi_{n,k}(t)-1|^2\to0$ along any sequence for which $\sum_k|\bar\phi_{n,k}(t)-1|$ stays bounded, so the row sum is close in law to the accompanying compound Poisson law with exponent $\sum_k(\bar\phi_{n,k}-1)$ plus drift $b$ for the sum centred by $a_n$. Convergence of these exponents to the Lévy-Khintchine exponent of $\mu$ is equivalent to the tail conditions and the small-jump variance condition, by uniqueness of the triplet; the tail conditions also prevent mass escaping to infinity. Pages needed: the centred accompanying-law approximation and continuity of the Lévy-Khintchine map.

## Depends on

- [Lévy–Khintchin representation on the real line](../levy-khintchin.md)
- [Khintchine's theorem on limits of infinitesimal triangular arrays](khintchine-limits-of-infinitesimal-arrays.md)

## Proof depends on

- [Lévy–Khintchin representation on the real line](../levy-khintchin.md)
- [Uniqueness of the Lévy–Khintchin triple](../uniqueness-of-the-levy-khintchin-triple.md)
- [Khintchine's theorem on limits of infinitesimal triangular arrays](khintchine-limits-of-infinitesimal-arrays.md)

## Sources

- V. V. Petrov, Sums of Independent Random Variables, Ergebnisse der Mathematik und ihrer Grenzgebiete 82, Springer (1975), Chapter IV (Theorems on Convergence to Infinitely Divisible Distributions), <https://doi.org/10.1007/978-3-642-65809-9>
- O. Kallenberg, Foundations of Modern Probability, 3rd ed., Probability Theory and Stochastic Modelling 99, Springer (2021), Chapter 8 (Infinite Divisibility and General Null Arrays), <https://doi.org/10.1007/978-3-030-61871-1>
