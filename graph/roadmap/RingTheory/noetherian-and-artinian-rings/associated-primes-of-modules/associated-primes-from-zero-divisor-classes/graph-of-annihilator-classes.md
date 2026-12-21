# The graph of zero divisors with equal annihilators identified

Let $R$ be a commutative Noetherian ring with identity. Use only its nonzero zero divisors: these are the elements $x\ne 0$ killed by at least one nonzero element of $R$. For such an $x$ put

$$\operatorname{ann}_R(x)=\{a\in R: ax=0\}.$$

The graph $\Gamma_E(R)$ has one vertex $[x]$ for each class under the relation $x\sim y$ if $\operatorname{ann}_R(x)=\operatorname{ann}_R(y)$. Two **distinct** vertices $[x]$ and $[y]$ share an edge precisely when $xy=0$. This test does not depend on the representatives. There is no loop, even when $x^2=0$.

## Depends on


- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md) and [Noetherian ring](../../noetherian-ring.md), for the standing assumptions on the ring.
- [The zero divisors on a module over a Noetherian ring are the elements of its associated primes](../zero-divisors-associated-primes.md), for zero divisors on the regular module $R$; the vertex representatives here exclude zero.
- [Over a Noetherian ring, the annihilator of a nonzero element lies in an associated prime](../associated-primes-nonempty.md), for the annihilator of an element.
- [Quotient set: the set of equivalence classes](../../../../SetTheory/sets-functions-relations/quotient-set.md), for the vertex set.
- [Nonzero zero divisors](../../../ideals-and-constructions/zero-divisor-graph/vertex.md)

## Proof depends on


- The paragraph before Definition 1.1 (v2, p. 2) justifies the edge test: equality of annihilators permits changing the first representative, and commutativity permits changing the second the same way.
- [Equal annihilators preserve the zero-product test](zero-product-under-equal-annihilators.md)

## Related results

- [The zero-divisor graph](../../../ideals-and-constructions/zero-divisor-graph/zero-divisor-graph.md), whose vertices are individual elements.
- [Adjacency in the zero-divisor graph](../../../ideals-and-constructions/zero-divisor-graph/adj-iff.md), for the edge test before passing to classes.

## Sources

- S. Spiroff and C. Wickham, [*A zero divisor graph determined by equivalence classes of zero divisors*](https://doi.org/10.1080/00927872.2010.488675), *Communications in Algebra* **39** (2011), no. 7. Locators are for the authors’ [arXiv:0801.0086v2](https://arxiv.org/pdf/0801.0086v2): Definition 1.1 and its setup, p. 2. In their introduction (p. 1), Spiroff and Wickham credit ideas from S. Mulay, §3 of their reference [7], as the inspiration for this construction.
