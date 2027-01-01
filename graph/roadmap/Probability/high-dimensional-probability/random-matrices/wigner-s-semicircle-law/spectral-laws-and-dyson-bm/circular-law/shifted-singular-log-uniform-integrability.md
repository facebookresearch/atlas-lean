# Uniform logarithmic integrability for shifted singular-value measures

For almost every complex shift, the empirical singular-value measures of normalized i.i.d. matrices have uniformly integrable logarithms almost surely. Their second moments stay bounded almost surely at every fixed shift.

Let $(X_{ij})_{i,j\ge 1}$ be an infinite array of independent, identically distributed complex random variables with $\mathbb E[X_{11}]=0$ and $\mathbb E[|X_{11}|^2]=1$. Write $A_n=n^{-1/2}(X_{ij})_{1\le i,j\le n}$ and $\nu_{n,z}$ for the empirical probability measure of the singular values of $A_n-zI_n$. For each fixed $z\in\mathbb C$, almost surely $\sup_n \int s^2\,d\nu_{n,z}(s)<\infty$. For Lebesgue-almost every $z\in\mathbb C$, almost surely $\nu_{n,z}(\{0\})=0$ for each $n$ and

$$
\lim_{L\to\infty}\sup_{n\ge 1}\int_{\{s>0:\,|\log s|>L\}} |\log s|\,d\nu_{n,z}(s)=0.
$$

## Depends on

- [Empirical spectral measure of a Hermitian matrix](../../empirical-spectral-measure-herm.md)
- [Singular values of a linear map](../../../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-values/singular-values.md)

## Proof depends on

- [Polynomial lower-tail bound for the least singular value](least-singular-value-polynomial-lower-tail.md)
- [Lower bound for intermediate shifted singular values](intermediate-shifted-singular-value-bound.md)
- [Weyl's inequality for singular values](../../../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-value-decomposition/weyl-s-inequality-for-singular-values/abs-singular-values-sub-le.md)

## Sources

- C. Bordenave and D. Chafaï, *Around the circular law*, Probab. Surv. 9 (2012), 1–89, [DOI](https://doi.org/10.1214/11-PS183), Eqs. (1.6) and (2.1), Remark 4.4, and §4.2, especially Eq. (4.9) and the estimates after Lemma 4.12.
