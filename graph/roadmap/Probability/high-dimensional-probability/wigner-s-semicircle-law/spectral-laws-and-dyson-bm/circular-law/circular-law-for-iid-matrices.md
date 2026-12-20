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
- [Circular law for the complex Ginibre ensemble](complex-ginibre-circular-law.md)
- [Universality of shifted singular-value measures](shifted-singular-value-universality.md)
- [Uniform logarithmic integrability for shifted singular-value measures](shifted-singular-log-uniform-integrability.md)

## Sources

- T. Tao and V. Vu, with an appendix by M. Krishnapur, *Random matrices: universality of ESDs and the circular law*, Ann. Probab. 38 (2010), 2023–2065, [DOI](https://doi.org/10.1214/10-AOP534).
- C. Bordenave and D. Chafaï, *Around the circular law*, Probab. Surv. 9 (2012), 1–89, [DOI](https://doi.org/10.1214/11-PS183), Theorem 2.2 and its proof in §4.2; §5.1 for the two-sequence replacement formulation.
- T. Tao, *Topics in Random Matrix Theory*, Graduate Studies in Mathematics 132, AMS (2012), [DOI](https://doi.org/10.1090/gsm/132), §2.8.
