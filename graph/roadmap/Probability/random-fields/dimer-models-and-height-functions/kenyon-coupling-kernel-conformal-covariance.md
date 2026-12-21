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

- Prove that for a black vertex $v$ and a fixed black target $w$ not adjacent to $v$, the coupling function satisfies $-C(v + \varepsilon, w) + C(v - \varepsilon, w) - i C(v + i\varepsilon, w) + i C(v - i\varepsilon, w) = 0$ (Kenyon, 1999, arXiv:math-ph/9910002v1, proof of Proposition 15, p. 17).
- Prove that in the scaling limit $-\partial_{x_1} F_0(z_1, z_2) - i \partial_{y_1} F_1(z_1, z_2) = 0$ (stated without proof in Kenyon, 1999, arXiv:math-ph/9910002v1, proof of Proposition 15, p. 17).
- Prove that $-\partial_{x_1} F_1(z_1, z_2) - i \partial_{y_1} F_0(z_1, z_2) = 0$ (stated without proof in Kenyon, 1999, arXiv:math-ph/9910002v1, proof of Proposition 15, p. 17).
- Prove that for each marked domain the kernels $F_0$ and $F_1$ are the unique functions with their pole, boundary and normalization properties ([Asymptotics of Kenyon's inverse Kasteleyn coupling function on Temperleyan domains](kenyon-discrete-harmonic-coupling-function-asymptotics.md)).
- Prove that, as a function of $z_2$, $F_0^V(f(z_1), f(z_2))$ has all the properties of $F_0^U(z_1, \cdot)$ except that its residue at $z_2 = z_1$ is $1/(\pi f'(z_1))$ (stated without proof in Kenyon, 1999, arXiv:math-ph/9910002v1, proof of Proposition 15, p. 18).
- Prove that, as a function of $z_2$, $F_1^V(f(z_1), f(z_2))$ has all the properties of $F_1^U(z_1, \cdot)$ except that its residue at $z_2 = z_1$ is $1/(\pi f'(z_1))$ (stated without proof in Kenyon, 1999, arXiv:math-ph/9910002v1, proof of Proposition 15, p. 18).
- Prove that, with $\alpha + i\beta = f'(z_1)$, $\alpha F_0^V(f(z_1), f(z_2)) + i\beta F_1^V(f(z_1), f(z_2)) = F_0^U(z_1, z_2)$ (Kenyon, 1999, arXiv:math-ph/9910002v1, proof of Proposition 15, p. 18).
- Prove that $i\beta F_0^V(f(z_1), f(z_2)) + \alpha F_1^V(f(z_1), f(z_2)) = F_1^U(z_1, z_2)$ (stated without proof in Kenyon, 1999, arXiv:math-ph/9910002v1, proof of Proposition 15, p. 18).

## Sources

- R. Kenyon, [*Conformal invariance of domino tiling*](https://doi.org/10.1214/aop/1019160260), Ann. Probab. 28 (2000), 759–795, [author version, arXiv:math-ph/9910002v1](https://arxiv.org/pdf/math-ph/9910002v1), §5.3, Proposition 15 and Eqs. (7)–(8), pp. 17–18. Equation (8) uses the complex conjugate of the derivative.
- arXiv:math-ph/9910002v1 (1999), read; published as R. Kenyon, *Annals of Probability* 28(2):759–795, 2000. The step locators follow this version.
