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

- [Subcritical scaling of a nonnegative matrix sum](subcritical-scaling-of-a-nonnegative-matrix-sum.md)
- [Entrywise comparison of scaled nonnegative resolvents](scaled-resolvent-comparison-for-nonnegative-matrices.md)
- [Monotonicity of the spectral radius on nonnegative matrices](../../../../Analysis/numerical-analysis/numerical-linear-algebra/stationary-iterative-methods/regular-splittings-and-m-matrices/spectral-radius-is-monotone-on-nonnegative-matrices.md)
- [Eigenvalue multisets depend continuously on the matrix](../../../../Analysis/numerical-analysis/numerical-linear-algebra/eigenvalue-error-bounds/eigenvalue-multisets-depend-continuously-on-the-matrix.md), for the continuity of the spectral radius

## Expansion

Check the sources for the hypotheses and exact locations of the threshold equivalence and the two quantitative inequalities. To handle equality, vary the shift from above and scale $F$ from below. For the comparison when $r<1$, allow $r=\rho(T)$: the resolvent need only be evaluated at shifts strictly greater than $r$.

## Related topics

- [$R_0$ as a threshold for the linearized infected subsystem](../../../../Biology/epidemiology/reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/is-hurwitz-sub-iff-r0-lt-one.md): the counterpart in continuous time

## Sources

- C.-K. Li and H. Schneider, *Applications of Perron–Frobenius theory to population dynamics*, J. Math. Biol. 44 (2002), 450–462, DOI 10.1007/s002850100132.
- J. M. Cushing and Y. Zhou, *The net reproductive value and stability in matrix population models*, Nat. Resour. Model. 8 (1994), 297–333, DOI 10.1111/j.1939-7445.1994.tb00188.x.
- J. M. Cushing, J. Biol. Dyn. 5 (2011), 277–297, DOI 10.1080/17513758.2010.491583.
