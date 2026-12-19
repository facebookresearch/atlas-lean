# Conformal covariance of Kenyon’s limiting coupling kernels

For bounded smooth Jordan domains $U,V$ with marked boundary points $b_U,b_V$, let $F_0^U,F_1^U$ and $F_0^V,F_1^V$ be the normalized [analytic kernels](kenyon-discrete-harmonic-coupling-function-asymptotics.md) for those marked domains. Write $F_+=F_0+F_1$ and $F_-=F_0-F_1$ in each domain. The kernel $F_+$ is holomorphic in both variables off the diagonal, and $F_-$ is antiholomorphic in its first variable and holomorphic in its second off the diagonal.

If $f:U\to V$ is a conformal bijection sending $b_U$ to $b_V$ by its boundary extension, then for all distinct $z,w\in U$,

$$F_+^U(z,w)=f'(z)F_+^V(f(z),f(w)),\qquad F_-^U(z,w)=\overline{f'(z)}F_-^V(f(z),f(w)).$$

## Depends on

- [Asymptotics of Kenyon's inverse Kasteleyn coupling function on Temperleyan domains](kenyon-discrete-harmonic-coupling-function-asymptotics.md) (the continuum boundary value kernels)

## Proof depends on

- [Asymptotics of Kenyon's inverse Kasteleyn coupling function on Temperleyan domains](kenyon-discrete-harmonic-coupling-function-asymptotics.md)

## Expansion

State the continuum Cauchy–Riemann identities in the source variable and the uniqueness rules for the boundary value kernels with the stated residue and marked-point normalization.

## Sources

- R. Kenyon, [*Conformal invariance of domino tiling*](https://doi.org/10.1214/aop/1019160260), Ann. Probab. 28 (2000), 759–795, [author version, arXiv:math-ph/9910002v1](https://arxiv.org/pdf/math-ph/9910002v1), §5.3, Proposition 15 and Eqs. (7)–(8), pp. 17–18. Equation (8) uses the complex conjugate of the derivative.
