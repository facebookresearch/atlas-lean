# The free binomial ring on a set is its integer-valued polynomial ring

For any set $S$, $\operatorname{Int}(\mathbb Z^S)$ with generators the coordinate polynomials $X_s$ is the free commutative binomial ring on $S$. Explicitly, if $B$ is a commutative binomial ring and $b:S\to B$ is any function, exactly one unital binomial-ring homomorphism $\operatorname{Int}(\mathbb Z^S)\to B$ sends each $X_s$ to $b(s)$.

## Depends on

- [Integer-valued rational polynomials in a set of variables](integer-valued-polynomials-on-integer-tuples.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Binomial structure from rising factorials](binomial-structure.md)
- [The binomial coefficient operation on a binomial structure](binomial-coefficient-operation.md)
- [Unital homomorphisms preserve binomial coefficients](homomorphisms-preserve-binomial-operations.md)

## Proof depends on


- [Vandermonde’s identity for commuting binomial arguments](vandermonde-for-commuting-elements.md), the addition law for the binomial operations in the reduction to binomial polynomials.
- [Integer-valued rational polynomials in a set of variables](integer-valued-polynomials-on-integer-tuples.md)
- [Binomial polynomials form an integral basis in one variable](binomial-polynomial-basis.md)
- [Unital homomorphisms preserve binomial coefficients](homomorphisms-preserve-binomial-operations.md)
- [Products of coordinate binomial polynomials form an integral basis](coordinate-binomial-product-basis.md)
- [Two nested binomial coefficients reduce to a single binomial sum](iterated-binomial-coefficient-expansion.md)

## Expansion

The coordinate product basis gives the unique finite integral expansion of each integer-valued polynomial, and the iterated-binomial identity reduces two nested operations of positive index on a single argument. The remaining step in Xantcha's term construction is to reduce an arbitrary finite expression in the generators, formed with ring operations and binomial operations, to that product basis. This requires combining Vandermonde's identity for sums with the reductions for negation, binomial coefficients of products, and products of binomial factors in the same coordinate, including the zero-index cases (Xantcha, *Polynomiality*, Chapter 1, Definition 1 and the proof of Theorem 7).

## Sources

- G. Horel, [*Binomial rings and homotopy theory*](https://geoffroy.horel.org/binomial.pdf), *J. Reine Angew. Math.* **813** (2024), 283–305, DOI `10.1515/crelle-2024-0039`, §1, pp. 3–4 of the author’s copy: the left adjoint to the forgetful functor on p. 3 applied to the polynomial ring on $S$ gives the ring of numerical polynomials immediately before Notation 1.4. The adjunction makes maps out of this ring correspond to choices of the images of the variables.

- Q. R. Xantcha, [*Binomial Rings: Axiomatisation, Transfer and Classification*](https://arxiv.org/pdf/1104.1931v4), arXiv:1104.1931v4, §3, description by binomial polynomials on p. 9 and Theorem 4 on p. 10.
- Q. Xantcha, [*Polynomiality*](https://www2.math.su.se/reports/2009/2/2009-2.pdf), Stockholm University licentiate thesis, Research Reports in Mathematics 2009:2, Chapter 1, §5, p. 17, and §8, Definition 3 and Theorem 7, pp. 18–19, for the embedding in rational algebras (§5) and the universal property and integer-valued polynomial model (§8).
