# Entrywise comparison of scaled nonnegative resolvents

Let $F,T$ be entrywise nonnegative real $n\times n$ matrices with $n\ge1$. Write $I$ for the identity and $\rho$ for spectral radius. For $s>\rho(T)$ put $G(s)=F(sI-T)^{-1}$. For all real $\rho(T)<u\le v$ one has the entrywise inequalities

$$
0\le vG(v)\le uG(u).
$$

In particular $v\rho(G(v))\le u\rho(G(u))$. The comparisons are non-strict, including when $T=0$.

## Depends on

- [Matrix Spectral Radius](../../../../Biology/systems-biology/gene-regulatory-network-dynamics/decomposable-multilayer-network-centralities/matrix-spectral-radius.md)

## Proof depends on

- [Neumann series under a spectral radius below one](m-matrices-and-hurwitz-stability/has-sum-pow-of-spectral-radius-lt-one.md)
- [Monotonicity of the spectral radius on nonnegative matrices](../../../../Analysis/numerical-analysis/numerical-linear-algebra/stationary-iterative-methods/regular-splittings-and-m-matrices/spectral-radius-is-monotone-on-nonnegative-matrices.md)

## Expansion

Check the source for the comparison of the two radii. Compare the scaled Neumann series before applying spectral radius monotonicity.

## Sources

- C.-K. Li and H. Schneider, *Applications of Perron–Frobenius theory to population dynamics*, J. Math. Biol. 44 (2002), 450–462, DOI 10.1007/s002850100132. The argument for this formulation is in the contributing change.
