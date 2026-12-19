# Bernoulli averaging of finite-rank determinantal intensities

**Lemma (Hough–Krishnapur–Peres–Virág, proof of Theorem 7, equation (15)).** Let $E$ be a locally compact Polish space with Radon measure $\mu$, let $\phi_1,\ldots,\phi_n$ be a finite orthonormal family in $L^2(E,\mu)$, and fix $\lambda_1,\ldots,\lambda_n\in[0,1]$. Choose independent Bernoulli variables $I_k$ with $\Pr(I_k=1)=\lambda_k$. Define the weighted kernel $K$ and the random projection kernel $K_I$ by

$$K(x,y)=\sum_{k=1}^n\lambda_k\phi_k(x)\overline{\phi_k(y)},\qquad K_I(x,y)=\sum_{k=1}^n I_k\phi_k(x)\overline{\phi_k(y)}.$$

Conditional on the indicators, sample a determinantal point process with kernel $K_I$, with the empty process when no index is selected. Write $\rho_m^I$ for its conditional $m$-point joint intensity. For each $m\geq 1$ and $\mu^{\otimes m}$-almost every $(x_1,\ldots,x_m)$,

$$\mathbb E\bigl[\rho_m^I(x_1,\ldots,x_m)\bigr]=\mathbb E\bigl[\det[K_I(x_i,x_j)]_{i,j=1}^m\bigr]=\det[K(x_i,x_j)]_{i,j=1}^m.$$

For $m\leq n$, each term in the Cauchy–Binet expansion of the random determinant contains a product of indicators with distinct indices. Independence replaces that product, on averaging, by the product of the corresponding $\lambda_k$ values. These are the terms in the expansion of the weighted determinant. For $m>n$, both determinants vanish by the rank bound.

## Depends on

- [Continuum determinantal point process](../determinantal-spectral-processes/continuum-determinantal-point-process.md)
- [Determinant density for a finite-rank determinantal projection](finite-rank-determinantal-projection-density.md)

## Sources

- J. B. Hough, M. Krishnapur, Y. Peres and B. Virág, *Determinantal processes and independence*, Probability Surveys 3 (2006), 206–229, §2, Algorithm 18, p. 214, equation (14), p. 216, and proof of Theorem 7, equations (15)–(16), p. 217, <https://doi.org/10.1214/154957806000000078>.
