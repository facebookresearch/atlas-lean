# The free binomial ring on a set is its integer-valued polynomial ring

For any set $S$, $\operatorname{Int}(\mathbb Z^S)$ with generators the coordinate polynomials $X_s$ is the free commutative binomial ring on $S$. Explicitly, if $B$ is a commutative binomial ring and $b:S\to B$ is any function, exactly one unital binomial-ring homomorphism $\operatorname{Int}(\mathbb Z^S)\to B$ sends each $X_s$ to $b(s)$.

## Depends on

- [Integer-valued rational polynomials in a set of variables](integer-valued-polynomials-on-integer-tuples.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Binomial structure from rising factorials](binomial-structure.md)
- [The binomial coefficient operation on a binomial structure](binomial-coefficient-operation.md)
- [Unital homomorphisms preserve binomial coefficients](homomorphisms-preserve-binomial-operations.md)

## Proof depends on

- [Integer-valued rational polynomials in a set of variables](integer-valued-polynomials-on-integer-tuples.md)
- [Binomial polynomials form an integral basis in one variable](binomial-polynomial-basis.md)
- [Unital homomorphisms preserve binomial coefficients](homomorphisms-preserve-binomial-operations.md)

## Expansion

The construction uses products of the one-variable binomial polynomials in finitely many coordinates and reduction of nested binomial operations to that form (Xantcha, Theorem 3 and §3, pp. 9–10).

## Related results

- [Multivariate polynomials over a commutative semiring](https://github.com/facebookresearch/atlas-lean/blob/af8911a76d44985706269e61c88ed8acae3cb2b1/graph/roadmap/Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)

## Sources

- Q. R. Xantcha, [*Binomial Rings: Axiomatisation, Transfer and Classification*](https://arxiv.org/pdf/1104.1931v4), arXiv:1104.1931v4, §3, description by binomial polynomials on p. 9 and Theorem 4 on p. 10.
- Q. Xantcha, [*Polynomiality*](https://www2.math.su.se/reports/2009/2/2009-2.pdf), Stockholm University licentiate thesis, Research Reports in Mathematics 2009:2, Chapter 1, §5, p. 17, and §8, Definition 3 and Theorem 7, pp. 18–19, for the universal property and the integer-valued polynomial model in an arbitrary set of variables.
