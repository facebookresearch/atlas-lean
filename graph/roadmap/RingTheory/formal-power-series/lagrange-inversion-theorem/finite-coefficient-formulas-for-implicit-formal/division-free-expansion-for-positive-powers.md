# A division-free expansion for positive powers of an implicit series

**Lemma (Sokal, proof of Theorem 3.5, equation (3.12)).** Let $R$ be a commutative ring with identity, let $w=(w_i)_{i\in I}$ be a family of indeterminates, and let $G\in R[[z,w]]$ satisfy $G(0,0)=0$ and $(\partial G/\partial z)(0,0)=0$. Let $\phi\in R[[w]]$ be the unique series with zero constant term satisfying $\phi=G(\phi,w)$. For every integer $\ell\ge 1$,

$$
\phi(w)^\ell=\sum_{m\ge 1}[\zeta^m]\,\zeta^\ell\left(G(\zeta,w)^m-\zeta\frac{\partial G}{\partial\zeta}(\zeta,w)G(\zeta,w)^{m-1}\right).
$$

Here $\zeta$ is an auxiliary indeterminate, the derivative is formal, and $[\zeta^m]$ extracts the coefficient of $\zeta^m$ as a series in $w$. The sum is interpreted coefficientwise in $w$.

Write $G(z,w)=\sum_{n\ge 0}g_n(w)z^n$. Sokal specializes the universal identity (3.5) by sending each universal indeterminate $g_n$ to $g_n(w)$. The universal power is a series in $g_0,g_1$ with polynomial coefficients in the other $g_n$, so the substitution requires only that $g_0(w)$ and $g_1(w)$ have zero constant term. The specialized solution is identified by uniqueness, and the last factor of (3.5) becomes $G(\zeta,w)-\zeta(\partial G/\partial\zeta)(\zeta,w)$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [A unit derivative gives a unique implicit formal series](a-unique-solution-with-zero-constant-term.md), for the fixed point.
- [Iterated partial derivative of a multivariate power series](../../partial-derivatives-of-multivariate-power-series/iterated-pderiv.md), for the derivative in $\zeta$.

## Proof depends on

- [A universal division-free Lagrange formula for positive powers](universal-division-free-lagrange-power-formula.md)

## Sources

- Alan D. Sokal, [*A Ridiculously Simple and Explicit Implicit Function Theorem*](https://www.mat.univie.ac.at/~slc/wpapers/s61Asokal2.pdf), *Séminaire Lotharingien de Combinatoire* 61A (2009), article B61Ad, final version of 15 July 2009, §3, the specialization preceding Theorem 3.5 and equation (3.12) in its proof, pp. 12–13.
