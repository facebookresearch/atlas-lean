# Circular law for non-Hermitian i.i.d. random matrices

For an $n\times n$ matrix with i.i.d. complex entries of mean zero and second absolute moment one, the empirical eigenvalue measure after scaling the matrix by $n^{-1/2}$ converges almost surely to the uniform probability measure on the unit disk, when the matrices are successive square blocks of one infinite array.

Let $(X_{ij})_{i,j\ge 1}$ be an infinite i.i.d. complex array with $\mathbb E[X_{11}]=0$ and $\mathbb E[|X_{11}|^2]=1$, and let $A_n=n^{-1/2}(X_{ij})_{1\le i,j\le n}$. Write $\lambda_1(A_n),\dots,\lambda_n(A_n)$ for its eigenvalues counted with algebraic multiplicity. Almost surely the probability measures $\mu_{A_n}=n^{-1}\sum_{j=1}^n \delta_{\lambda_j(A_n)}$ converge weakly to

$$
\mu_{\mathrm{circ}}(dz)=\frac{1}{\pi}\mathbf{1}_{\{|z|\le 1\}}\,d\operatorname{Leb}_{\mathbb C}(z),
$$

where $\operatorname{Leb}_{\mathbb C}$ is planar Lebesgue measure.

## Proof depends on

- [Girko's Hermitization identity](../girko-hermitization-identity.md)
- [Replacement by comparison of logarithmic potentials](logarithmic-potential-replacement-principle.md)
- [Circular law for the complex Ginibre ensemble](../complex-ginibre-circular-law.md)
- [Universality of shifted singular-value measures](shifted-singular-value-universality.md)
- [Uniform logarithmic integrability for shifted singular-value measures](shifted-singular-log-uniform-integrability.md)

## Proof outline

On a product probability space, take an auxiliary array of independent standard complex Gaussian entries and let $G_n$ be its normalized upper-left $n\times n$ block, with the same normalization as $A_n$. Write $I_n$ for the identity matrix. At each fixed $z\in\mathbb C$, the shifted log-determinant comparison gives eventual invertibility of $A_n-zI_n$ and $G_n-zI_n$ and almost-sure convergence of their normalized log-determinant difference to zero. The determinants are jointly measurable in the sample and $z$, so Fubini's theorem gives one event of probability one on which this convergence holds for Lebesgue-almost every $z$.

The strong law gives $n^{-1}\|A_n\|_{\mathrm{HS}}^2\to 1$ and $n^{-1}\|G_n\|_{\mathrm{HS}}^2\to 1$ almost surely, where $\|C\|_{\mathrm{HS}}^2$ is the sum of squared moduli of the entries of $C$. To apply the strong law, enumerate each array by successively adjoining the entries of each larger square; the first $n^2$ terms then give the upper-left $n\times n$ block. The replacement principle now makes the two empirical spectral distributions asymptotically equal on bounded continuous tests. The Gaussian circular law gives their common limit. The resulting assertion about $A_n$ alone has probability one on the original probability space.

## Sources

- T. Tao and V. Vu, with an appendix by M. Krishnapur, *Random matrices: universality of ESDs and the circular law*, Ann. Probab. 38 (2010), 2023–2065, [DOI](https://doi.org/10.1214/10-AOP534).
- C. Bordenave and D. Chafaï, *Around the circular law*, Probab. Surv. 9 (2012), 1–89, [DOI](https://doi.org/10.1214/11-PS183), Theorem 2.2 and its proof in §4.2; §5.1 for the two-sequence replacement formulation.
- T. Tao, *Topics in Random Matrix Theory*, Graduate Studies in Mathematics 132, AMS (2012), [DOI](https://doi.org/10.1090/gsm/132), §2.8.
