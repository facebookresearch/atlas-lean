# Ginibre's eigenvalue density for the complex Ginibre ensemble

The eigenvalues of a square matrix with independent standard complex Gaussian entries form a determinantal point process in the plane with an explicit density and kernel, computed by Ginibre.

**Theorem (Ginibre).** Let $G$ be an $n\times n$ random matrix whose entries are independent standard complex Gaussian variables, with density $\pi^{-1}e^{-|z|^2}$ with respect to Lebesgue measure on $\mathbb C\cong\mathbb{R}^2$. Then almost surely $G$ has $n$ distinct eigenvalues, and their joint law, symmetrized over orderings, has density on $\mathbb C^n$

$$
p_n(z_1,\dots,z_n)=\frac{1}{\pi^n\prod_{k=1}^{n}k!}\prod_{1\le j<k\le n}|z_j-z_k|^2\prod_{j=1}^ne^{-|z_j|^2}
$$

with respect to Lebesgue measure. Equivalently, the eigenvalues form a determinantal point process on $\mathbb C$ with respect to Lebesgue measure, with kernel

$$
K_n(z,w)=\frac1\pi\sum_{k=0}^{n-1}\frac{(z\bar w)^k}{k!}\,e^{-(|z|^2+|w|^2)/2}.
$$

In particular the expected empirical eigenvalue distribution of $G/\sqrt n$ converges to the uniform law on the unit disc.

## Expansion

Use the Schur decomposition $G=U(\Lambda+T)U^*$ with $U$ unitary, $\Lambda$ diagonal and $T$ strictly upper triangular; the Jacobian of this change of variables is $\prod_{j<k}|\lambda_j-\lambda_k|^2$, and the Gaussian density factorizes as $e^{-\sum|\lambda_j|^2}e^{-\sum|t_{jk}|^2}$, so integrating out $U$ and $T$ gives $p_n$. Writing the Vandermonde product as a determinant and orthonormalizing the monomials $z^k$ with respect to $e^{-|z|^2}$ gives the kernel. Pages needed: the complex Schur decomposition and its Jacobian, and the determinantal structure of orthogonal-polynomial ensembles.

## Depends on

- [Joint eigenvalue density of the Gaussian orthogonal and unitary ensembles](../../high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/gaussian-ensembles-joint-eigenvalue-density.md)
- [Continuum determinantal point process](../../point-processes/determinantal-spectral-processes/continuum-determinantal-point-process.md)

## Proof depends on

- [Joint eigenvalue density of the Gaussian orthogonal and unitary ensembles](../../high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/gaussian-ensembles-joint-eigenvalue-density.md)
- [Continuum determinantal point process](../../point-processes/determinantal-spectral-processes/continuum-determinantal-point-process.md)
- [Circular law for non-Hermitian i.i.d. random matrices](../../high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/circular-law-theorem.md)

## Sources

- J. Ginibre, Statistical ensembles of complex, quaternion, and real matrices, Journal of Mathematical Physics 6(3) (1965), 440-449, eigenvalue density of the complex ensemble, <https://doi.org/10.1063/1.1704292>
