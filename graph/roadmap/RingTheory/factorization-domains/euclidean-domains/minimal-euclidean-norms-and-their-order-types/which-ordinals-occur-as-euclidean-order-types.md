# The Euclidean order types are exactly the ordinal powers of omega

An ordinal $\rho$ is the Euclidean order type of some commutative integral domain if and only if $\rho=\omega^\alpha$ for an ordinal $\alpha$. Here $\omega$ is the least infinite ordinal and exponentiation is ordinal exponentiation. Equivalently, the possible types are precisely the nonzero additively indecomposable ordinals: none of them is the ordinary ordinal sum of two smaller ordinals.

The type being classified is the image of the **least** Euclidean norm, or equivalently the least ordinal strictly greater than each value of some Euclidean norm. The domain may depend on $\alpha$.

## Depends on

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../../Algebra/rings-and-fields/domain.md)
- [The first division stage gives the least Euclidean norm](first-entry-in-the-division-stages.md)
- [For ordinals, inclusion is membership or equality](../../../../SetTheory/axiomatic-set-theory/transitive-sets-and-von-neumann-ordinals/ordinal-subset-iff-member-or-equal.md), for ordinals as ordered sets of predecessors.

## Proof depends on

- [The minimal norm of a product bounds the Hessenberg sum](a-product-bound-using-the-natural-sum.md), used in the restriction on the leading term of the Cantor normal form.
- [Well-founded induction](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/well-founded-induction.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Multivariate polynomials and their coefficients](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/README.md), for the rings formed by adjoining independent polynomial variables in §4.
- Conidis–Nielsen–Tombs, §4 after (4.2) (v2, p. 4): a polynomial ring over a field, in any set of variables, is a unique factorization domain, which makes (4.2) independent of the choice and order of the prime factors.
- [Irreducible elements in a monoid](../../../../Algebra/divisibility-and-gcd/irreducible-elements.md), for the irreducible factors in the norm construction.
- [Prime elements in a commutative monoid with zero](../../../../Algebra/divisibility-and-gcd/prime-elements.md), for the special prime factors in that construction.
- [Localization preserves unique factorization of the multiplicative monoid](../../criteria-for-unique-factorization/localization-preserves-factorization.md), for localization at a multiplicative set; the constructed set of denominators consists of elements assigned value zero.

For necessity, Corollary 3.4 uses powers of an element whose minimal norm is the leading power of $\omega$ in the proposed type. Unless that power is already the entire type, the product bound forces a norm too large. For realization, §4 adjoins variables supplying quotients, gives selected prime remainders lower values, and localizes the resulting union. Lemma 4.4 checks Euclidean division; Lemma 4.7 identifies the constructed norm with the pointwise minimum. The last step of §4 checks that its range is exactly the prescribed ordinal.
- [The quotient-adjoining ring and its factorization value](quotient-adjoining-ring-and-its-factorization-value.md)
- [The factorization value has the prescribed ordinal range](range-of-the-constructed-factorization-value.md)
- [The constructed factorization value is a Euclidean norm](the-constructed-factorization-value-is-euclidean.md)
- [The constructed Euclidean norm is pointwise least](the-constructed-euclidean-norm-is-minimal.md)

## Expansion

For realization, use the quotient-adjoining construction of §4, Lemma 4.4 for division, Lemma 4.7 for pointwise minimality, and the range computation on p. 6 to identify the order type. For necessity, formalize the Cantor normal form argument of Corollary 3.4 (pp. 3–4): if the leading power of $\omega$ is strictly below the type, choose an element of that minimal norm and iterate the Hessenberg product bound until its power has norm above the type. Assemble both directions using the division-stage characterization of the order type.

## Related results

- [A natural-number Euclidean function on an integral domain](../euclidean-division.md)
- [A Euclidean domain in the classical sense that is not a field has a universal side divisor](../../euclidean-domain-has-universal-side-divisor.md)

## Sources

- Chris J. Conidis, Pace P. Nielsen and Vandy Tombs, [*Transfinitely valued Euclidean domains have arbitrary indecomposable order type*](https://arxiv.org/pdf/1703.02631v2), *Communications in Algebra* 47 (2019), no. 3, 1105–1113. Locators in the authors’ arXiv:1703.02631v2: Theorem 1.2, §1, p. 1; the description of indecomposability in §2, p. 2; Corollary 3.4 and §4, pp. 3–6, including Lemmas 4.4 and 4.7 and the final range argument on p. 6.
