# Spectral radius bound from a positive vector

Let $K$ be a real $n\times n$ matrix with nonnegative entries, where $n\ge 1$, and let $v\in\mathbb R^n$ have strictly positive entries. If $\beta\ge 0$ and $Kv\le\beta v$ entrywise, then

$$\rho(K)\le\beta,$$

where $\rho(K)$ is the maximum modulus of an eigenvalue of the [complexification of $K$](../../perron-frobenius-theorem/to-complex-matrix.md). No irreducibility hypothesis is needed.

## Related topics

- [The operator norm of a nonnegative matrix is bounded by its row sums](linfty-op-norm-le-iff-of-nonneg.md)
- [Equal spectral radii of the products AB and BA](../../../../eigenvalues-and-canonical-forms/eigenvalues-of-the-products-ab-and-ba/spectral-radius-mul-comm.md)
- [Spectral radius formula in a complex Banach algebra](../../../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/spectral-radius-formula.md)

## Sources

- S. Friedland, [*The Collatz–Wielandt quotient for pairs of nonnegative operators*](https://dml.cz/manakin/bitstream/handle/10338.dmlcz/148366/AplMat_65-2020-5_3.pdf), *Applications of Mathematics* 65 (2020), 557–597, equation (2), p. 558, for $\rho(K)=\inf_{x>0}\max_i (Kx)_i/x_i$. The upper bound in terms of $Kv\le\beta v$ is the single-vector consequence derived here.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013, Theorem 8.1.26, inequality (8.1.27), and Corollary 8.1.29, p. 522. This is the upper bound; the lower inequality holds with the trivial lower test value $0$.
