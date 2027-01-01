# Normalization of the Jackson product weights

Given an open Jackson network with single servers and a traffic solution $\Lambda$ with $0\le\Lambda_i<\mu_i$ for every station $i$, put $\rho_i=\Lambda_i/\mu_i$ and let $\pi$ be the Jackson product weights on $S=\mathbb Z_{\ge0}^N$,

$$
\pi(n)=\prod_{i=1}^N (1-\rho_i)\rho_i^{n_i}\qquad(n\in S).
$$

Then $\pi(n)\ge0$ for every $n\in S$, and the family $(\pi(n))_{n\in S}$ is summable with

$$
\sum_{n\in S}\pi(n)=1.
$$

So $\pi$ is a probability distribution on $S$.

## Expansion

Separate the sum of one geometric factor from the summation of a finite product of nonnegative summable families over $\mathbb Z_{\ge0}^N$.

## Depends on

- [Product weights for an open Jackson network](open-jackson-product-weights.md)

## Proof depends on

- [Normalization of the geometric law](../../distributions/discrete/geometric-distribution/has-sum-geometric-trials-pmf.md): for the sum of each factor over $n_i\ge0$, the trial law with success parameter $1-\rho_i>0$ shifted down by one.

## Sources

The summation is derived here. The proof is in the commit message. The following reference is for the product weights only.

- H. Daduna, [*Stochastic Networks with Product Form Equilibrium*](https://doi.org/10.1016/S0169-7161(01)19013-9), *Handbook of Statistics* 19 (2001), Theorem 2.6, p. 314, equation (3) and the displayed formula for $\pi_j$: the normalized geometric factors of the product law (not read; unverified).
