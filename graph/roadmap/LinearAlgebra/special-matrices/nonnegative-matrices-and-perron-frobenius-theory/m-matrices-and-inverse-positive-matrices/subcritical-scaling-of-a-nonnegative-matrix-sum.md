# Subcritical scaling of a nonnegative matrix sum

Let $F,T$ be entrywise nonnegative real $n\times n$ matrices, $n\ge1$. Write $I$ for the identity and $\rho$ for spectral radius. For a real $\lambda>\rho(T)$, the matrix $\lambda I-T$ is invertible. For every real $a\ge0$,

$$
\rho(T+aF)<\lambda
\quad\Longleftrightarrow\quad
a\,\rho\bigl(F(\lambda I-T)^{-1}\bigr)<1.
$$

In particular the equivalence includes $a=0$ and does not require the spectral radius on the right to be positive.

## Depends on

- [Matrix Spectral Radius](../../../../Biology/systems-biology/gene-regulatory-network-dynamics/decomposable-multilayer-network-centralities/matrix-spectral-radius.md)

## Proof depends on

- [A nonnegative inverse of I − B forces ρ(B) < 1](../../../../Analysis/numerical-analysis/numerical-linear-algebra/stationary-iterative-methods/regular-splittings-and-m-matrices/nonnegative-inverse-forces-spectral-radius-below-one.md)
- [Convergence of regular splittings](../../../../Analysis/numerical-analysis/numerical-linear-algebra/stationary-iterative-methods/regular-splittings-and-m-matrices/regular-splitting-convergence.md)
- [Equal spectral radii of the products AB and BA](../../../eigenvalues-and-canonical-forms/eigenvalues-of-the-products-ab-and-ba/spectral-radius-mul-comm.md)

## Expansion

Check the source for the hypotheses on the two matrices. Apply the regular splitting criterion with the shifted matrix as the invertible part, keeping the factor order explicit.

## Sources

- C.-K. Li and H. Schneider, *Applications of Perron–Frobenius theory to population dynamics*, J. Math. Biol. 44 (2002), 450–462, DOI 10.1007/s002850100132. The argument for this formulation is in the contributing change.
