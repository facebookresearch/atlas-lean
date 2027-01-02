# Khintchine's theorem on limits of infinitesimal triangular arrays

Limits in distribution of row sums of uniformly asymptotically negligible triangular arrays with independent entries within each row are exactly the infinitely divisible laws.

**Theorem (Khintchine).** For each $n\ge1$ let $X_{n,1},\dots,X_{n,k_n}$ be independent real random variables, with $k_n\to\infty$, such that the array is uniformly asymptotically negligible:

$$
\lim_{n\to\infty}\max_{1\le k\le k_n}P(|X_{n,k}|>\varepsilon)=0\quad\text{for every }\varepsilon>0 .
$$

If there are constants $a_n\in\mathbb{R}$ such that $\sum_{k=1}^{k_n}X_{n,k}-a_n$ converges in distribution to a probability measure $\mu$, then $\mu$ is infinitely divisible. Conversely, every infinitely divisible law on $\mathbb{R}$ arises as such a limit, already from arrays whose rows consist of independent identically distributed variables with $a_n=0$.

## Expansion

The converse is immediate: if $\mu=\mu_n^{*n}$, take rows of $n$ independent variables with law $\mu_n$. For the direct part, centre each entry by its truncated mean $\beta_{n,k}=E[X_{n,k}\mathbf 1\{|X_{n,k}|\le1\}]$; for the centred entries, negligibility and tightness of the row sums give $\max_k|\bar\phi_{n,k}(t)-1|\to0$ and $\sup_n\sum_k|\bar\phi_{n,k}(t)-1|<\infty$ locally uniformly, so $\prod_k\bar\phi_{n,k}$ is asymptotically equal to $\exp\sum_k(\bar\phi_{n,k}-1)$, the characteristic function of a compound Poisson law. The row sums are therefore asymptotically the accompanying infinitely divisible laws shifted by the deterministic drift $\sum_k\beta_{n,k}-a_n$, and weak limits of infinitely divisible laws are infinitely divisible. Pages needed: the centred accompanying-law theorem and weak closedness of infinite divisibility.

## Depends on

- [Infinitely divisible measures](../infinitely-divisible-distributions/is-infinitely-divisible.md)

## Proof depends on

- [Infinitely divisible measures](../infinitely-divisible-distributions/is-infinitely-divisible.md)
- [Characteristic function of a measure](../../characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/char-fun.md)
- [Lévy's continuity theorem](../../characteristic-functions/levy-continuity-theorem/levy-continuity-of-char-fun.md)

## Sources

- V. V. Petrov, Sums of Independent Random Variables, Ergebnisse der Mathematik und ihrer Grenzgebiete 82, Springer (1975), Chapter IV (Theorems on Convergence to Infinitely Divisible Distributions), <https://doi.org/10.1007/978-3-642-65809-9>
- O. Kallenberg, Foundations of Modern Probability, 3rd ed., Probability Theory and Stochastic Modelling 99, Springer (2021), Chapter 8 (Infinite Divisibility and General Null Arrays), <https://doi.org/10.1007/978-3-030-61871-1>
