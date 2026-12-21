# Determinantal weights characterize shape dominance

**Lemma (Bruns and Conca, Lemma 2.1).** For a bitableau shape $\lambda=(\lambda_1,\ldots,\lambda_w)$ and a positive integer $t$, define its weight at $t$ by

$$\gamma_t(\lambda)=\sum_{i=1}^{w}\max(\lambda_i-t+1,0).$$

For two bitableau shapes $\rho$ and $\sigma$, the dominance inequality $\rho\le\sigma$ holds if and only if $\gamma_t(\rho)\le\gamma_t(\sigma)$ for every positive integer $t$.

## Depends on

- [Dominance order on bitableau shapes](dominance-order-on-bitableau-shapes.md), for the order $\rho\le\sigma$.

## Sources

- Winfried Bruns and Aldo Conca, [*Gröbner bases and determinantal ideals*](https://arxiv.org/pdf/math/0302058v3), arXiv:math/0302058v3 (11 August 2003), §2, arXiv p. 12, definition of $\gamma_t$ on sequences and Lemma 2.1. Published in *Commutative Algebra, Singularities and Computer Algebra* (2003), 9–66.
