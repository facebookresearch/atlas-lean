# The spectral radii of F + T and F(I − T)⁻¹ lie on the same side of one

Let $n \ge 1$ and let $F$ and $T$ be real $n \times n$ matrices with nonnegative entries. Write $\rho$ for the spectral radius and suppose that $\rho(T) < 1$, so that $I - T$ is invertible. Let

$$
r = \rho(F + T), \qquad R_0 = \rho\bigl( F (I - T)^{-1} \bigr) .
$$

Then exactly one of the following holds:

$$
R_0 \le r < 1, \qquad r = R_0 = 1, \qquad 1 < r \le R_0 .
$$

More generally, for every real number $\lambda > \rho(T)$ the number $\rho\bigl( F (\lambda I - T)^{-1} \bigr)$ is less than, equal to or greater than $1$ according as $\rho(F + T)$ is less than, equal to or greater than $\lambda$. No irreducibility is assumed.

## Depends on

- [Matrix Spectral Radius](../../../../Biology/systems-biology/gene-regulatory-network-dynamics/decomposable-multilayer-network-centralities/matrix-spectral-radius.md)

## Proof depends on

- [A nonnegative inverse of I − B forces ρ(B) < 1](../../../../Analysis/numerical-analysis/numerical-linear-algebra/stationary-iterative-methods/regular-splittings-and-m-matrices/nonnegative-inverse-forces-spectral-radius-below-one.md)
- [Convergence of regular splittings](../../../../Analysis/numerical-analysis/numerical-linear-algebra/stationary-iterative-methods/regular-splittings-and-m-matrices/regular-splitting-convergence.md), for the splitting $I - F - T = (I - T) - F$
- [Equal spectral radii of the products AB and BA](../../../eigenvalues-and-canonical-forms/eigenvalues-of-the-products-ab-and-ba/spectral-radius-mul-comm.md)
- [Monotonicity of the spectral radius on nonnegative matrices](../../../../Analysis/numerical-analysis/numerical-linear-algebra/stationary-iterative-methods/regular-splittings-and-m-matrices/spectral-radius-is-monotone-on-nonnegative-matrices.md)
- [Eigenvalue multisets depend continuously on the matrix](../../../../Analysis/numerical-analysis/numerical-linear-algebra/eigenvalue-error-bounds/eigenvalue-multisets-depend-continuously-on-the-matrix.md), for the continuity of the spectral radius
- [Neumann series under a spectral radius below one](m-matrices-and-hurwitz-stability/has-sum-pow-of-spectral-radius-lt-one.md)

## Expansion

A good expansion gets the case of $r < 1$ from the convergence of regular splittings, the case of equality by scaling $F$ and by varying $\lambda$, and the two inequalities between $r$ and $R_0$ from a comparison of Neumann series. It also finds the exact places of the equivalence and of the two inequalities in the works of Cushing and Zhou and of Li and Schneider.

## Related topics

- [$R_0$ as a threshold for the linearized infected subsystem](../../../../Biology/epidemiology/reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/is-hurwitz-sub-iff-r0-lt-one.md): the counterpart in continuous time

## Sources

- C.-K. Li and H. Schneider, Applications of Perron–Frobenius theory to population dynamics, J. Math. Biol. 44 (2002), 450–462, <https://doi.org/10.1007/s002850100132>, as cited in J. M. Cushing, J. Biol. Dyn. 5 (2011), 277–297, <https://doi.org/10.1080/17513758.2010.491583>, Theorem 1(a) (not read; unverified), for the equivalence.
- J. M. Cushing and Y. Zhou, The net reproductive value and stability in matrix population models, Nat. Resour. Model. 8 (1994), 297–333, <https://doi.org/10.1111/j.1939-7445.1994.tb00188.x>, as cited in Cushing (2011), Theorem 1(a) (not read; unverified), for the equivalence.

The proof is derived here.
