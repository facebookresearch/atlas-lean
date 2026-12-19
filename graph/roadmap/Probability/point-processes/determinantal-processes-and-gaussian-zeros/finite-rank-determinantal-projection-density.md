# Determinant density for a finite-rank determinantal projection

**Lemma (Hough–Krishnapur–Peres–Virág, Lemma 21).** Let $E$ be a locally compact Polish space with Radon measure $\mu$, and let $\phi_1,\ldots,\phi_n$ be an orthonormal family in $L^2(E,\mu)$ with $n\geq 1$. Define the projection kernel $K(x,y)=\sum_{k=1}^n\phi_k(x)\overline{\phi_k(y)}$ using measurable representatives. The function

$$p(x_1,\ldots,x_n)=\frac{1}{n!}\det\bigl[K(x_i,x_j)\bigr]_{i,j=1}^n$$

is a probability density with respect to $\mu^{\otimes n}$. An ordered tuple drawn from this density has distinct coordinates almost surely, and forgetting their order gives a determinantal point process with kernel $K$.

The determinant is nonnegative because its matrix is a Gram matrix, and it vanishes on repeated coordinates. On expanding it as a product of two determinants and integrating, orthonormality leaves only the terms in which the two permutations agree, giving integral $n!$. Integrating out coordinates as in equation (13) and applying Cauchy–Binet gives the lower joint intensities.

## Depends on

- [Continuum determinantal point process](../determinantal-spectral-processes/continuum-determinantal-point-process.md)

## Sources

- J. B. Hough, M. Krishnapur, Y. Peres and B. Virág, *Determinantal processes and independence*, Probability Surveys 3 (2006), 206–229, Remark 5, p. 209, and §2, Lemma 21 and equations (13)–(14), pp. 215–216, <https://doi.org/10.1214/154957806000000078>.
