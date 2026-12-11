# Universality of shifted singular-value measures

At each fixed complex shift, the empirical singular-value distribution of a normalized i.i.d. matrix converges almost surely to a law that does not depend on the entry distribution beyond its centered unit-variance normalization.

There is a family of deterministic probability measures $(\nu_z)_{z\in\mathbb C}$ on $[0,\infty)$ that works for every centered unit-variance complex entry law as follows. For an infinite i.i.d. array $(X_{ij})_{i,j\ge 1}$ with $\mathbb E[X_{11}]=0$ and $\mathbb E[|X_{11}|^2]=1$, put $A_n=n^{-1/2}(X_{ij})_{1\le i,j\le n}$. For each fixed $z\in\mathbb C$, almost surely,

$$
\frac{1}{n}\sum_{j=1}^n\delta_{s_j(A_n-zI_n)}\ \longrightarrow\ \nu_z
$$

weakly, where $s_1(M)\ge\cdots\ge s_n(M)$ are the singular values of $M$ and $I_n$ is the identity matrix. The family is in particular the same as for the complex Gaussian entry law.

## Depends on

- [Empirical spectral measure of a Hermitian matrix](../../empirical-spectral-measure-herm.md)
- [Singular values of a linear map](../../../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-values/singular-values.md)

## Proof depends on

- [Stieltjes transform of a probability measure](../stieltjes-transform-and-inversion.md)
- [Stieltjes transforms and weak convergence](../stieltjes-transform-weak-convergence-criterion.md)

## Sources

- C. Bordenave and D. Chafaï, *Around the circular law*, Probab. Surv. 9 (2012), 1–89, [DOI](https://doi.org/10.1214/11-PS183), Theorem 4.9, Corollary 4.10, and §4.5.
