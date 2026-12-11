# Integer-valued rational polynomials in a set of variables

For a set $S$, write $\operatorname{Int}(\mathbb Z^S)$ for the subring of $\mathbb Q[X_s\mid s\in S]$ consisting of polynomials $f$ such that $f(a)\in\mathbb Z$ for every assignment $a:S\to\mathbb Z$. Each polynomial uses only finitely many of the variables, even when $S$ is infinite.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Subring containing the identity](../../../../Algebra/rings-and-fields/subring-with-identity.md)

## Expansion

The construction needs the evaluation of finite polynomials on arbitrary sets of integer coordinates (Elliott, §2, p. 3; Horel, §1, p. 3).

## Related results

- [Multivariate polynomials over a commutative semiring](https://github.com/facebookresearch/atlas-lean/blob/af8911a76d44985706269e61c88ed8acae3cb2b1/graph/roadmap/Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [The triangular-number function is not LIP on the integers](../../locally-integer-polynomial-functions/triangular-not-mem-lip-subring-univ.md)

## Sources

- J. Elliott, [*Idempotent plethories*](https://arxiv.org/pdf/1505.06493v1), arXiv:1505.06493v1, §2, p. 3, definition of the integer-valued polynomial ring, applied to the integer lattice.
- G. Horel, [*Binomial rings and homotopy theory*](https://arxiv.org/pdf/2211.02349v1), arXiv:2211.02349v1, §1, p. 3, paragraph preceding Notation 1.4.
