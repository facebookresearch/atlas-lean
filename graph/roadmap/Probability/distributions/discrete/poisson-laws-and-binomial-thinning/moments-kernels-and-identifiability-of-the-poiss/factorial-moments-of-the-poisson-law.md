# Factorial moments of the Poisson law

Let $\lambda \ge 0$, let $Z$ be a random variable with the Poisson law of mean $\lambda$, $\mathbb{P}(Z = n) = e^{-\lambda} \lambda^n / n!$ for $n \in \mathbb{N}$, and let $k \in \mathbb{N}$. The $k$-th falling factorial $(Z)_k = Z(Z-1)\cdots(Z-k+1)$, with $(Z)_0 = 1$, is integrable and

$$\mathbb{E}\big[(Z)_k\big] = \lambda^k,$$

with the convention $0^0 = 1$, so that for $\lambda = 0$ the value is $1$ at $k = 0$ and $0$ for $k \ge 1$.

## Depends on

- [Poisson law as a probability measure](../../../../central-limit-theorems/poisson-limit-theorem/poisson-prob-measure.md)

## Proof depends on

None.

## Sources

- M. J. Zhang, V. Ntranos, D. Tse, "Determining sequencing depth in a single-cell RNA-seq experiment", Nature Communications 11 (2020) 774, Supplementary Information, Supplementary Note 5, Section 5.1, Fact 1, p. 34 (stated for a Poisson variable of rate $\lambda$; the case $k = 0$ and the convention at $\lambda = 0$ are this page's), <https://doi.org/10.1038/s41467-020-14482-y>.
