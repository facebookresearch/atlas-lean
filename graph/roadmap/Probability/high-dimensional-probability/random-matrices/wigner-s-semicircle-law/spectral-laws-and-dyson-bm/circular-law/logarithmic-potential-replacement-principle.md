# Replacement by comparison of logarithmic potentials

Two sequences of random matrices have asymptotically the same empirical eigenvalue statistics if their logarithmic potentials differ by a term tending to zero almost everywhere and the logarithmic tails of their unshifted singular-value measures are uniformly integrable.

Let $A_n,B_n$ be complex $n\times n$ random matrices on a common probability space. For a matrix $A$, let $\mu_A$ and $\nu_A$ be the empirical probability measures of its eigenvalues (counted with algebraic multiplicity) and its singular values, respectively. Assume that for Lebesgue-almost every $z\in\mathbb C$, almost surely,

$$
U_{\mu_{A_n}}(z)-U_{\mu_{B_n}}(z)\longrightarrow 0,
$$

and that $s\mapsto\log(1+s)$ is almost surely uniformly integrable along both sequences $(\nu_{A_n})_n$ and $(\nu_{B_n})_n$. Then almost surely $\int f\,d\mu_{A_n}-\int f\,d\mu_{B_n}\to 0$ for every bounded continuous $f:\mathbb C\to\mathbb R$.

## Depends on

- [Logarithmic potential of a planar probability measure](../logarithmic-potential-and-girko-hermitization.md)
- [Empirical spectral measure of a Hermitian matrix](../../empirical-spectral-measure-herm.md)
- [Singular values of a linear map](../../../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-values/singular-values.md)

## Proof depends on

- [Local integrability of the logarithmic potential](../logarithmic-potential-locally-integrable.md)
- [The logarithmic potential recovers its measure](../laplacian-of-the-logarithmic-potential.md)

## Sources

- C. Bordenave and D. Chafaï, *Around the circular law*, Probab. Surv. 9 (2012), 1–89, [DOI](https://doi.org/10.1214/11-PS183), Lemma 5.1 in §5.1 and the argument of Lemma 4.3 in §4.1.
