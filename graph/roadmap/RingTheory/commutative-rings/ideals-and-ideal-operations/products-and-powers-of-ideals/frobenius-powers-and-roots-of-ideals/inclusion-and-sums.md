# Frobenius roots preserve inclusion and sums

Let $R$ be a regular $F$-finite commutative ring of prime characteristic $p$, and set $q=p^e$ for $e\geq1$. For ideals $I,J$ of $R$, inclusion $I\subseteq J$ implies $I^{[1/q]}\subseteq J^{[1/q]}$. In addition,

$$(I+J)^{[1/q]}=I^{[1/q]}+J^{[1/q]},\qquad (I\cap J)^{[1/q]}\subseteq I^{[1/q]}\cap J^{[1/q]}.$$

The intersection assertion here is containment; the equality for Frobenius powers of intersections is a different statement.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../ideal.md)
- [The least ideal defining a Frobenius root](least-root.md)

## Proof depends on

- [The least ideal defining a Frobenius root](least-root.md)
- [Generators and iteration of Frobenius powers](generators-and-iteration.md)

## Expansion

The remaining proof ingredient is that the Frobenius power of the sum of two ideals is the sum of their Frobenius powers. Leastness then supplies the reverse inclusion in the sum formula.

## Related results

- [Taking a Frobenius power term by term in a finite sum](https://github.com/facebookresearch/atlas-lean/blob/a3528b67432abc566e98f4edc85fb6cafedb788c/graph/roadmap/Algebra/rings-and-fields/frobenius-endomorphism-basics/finite-sums.md)

## Sources

- M. Blickle, M. Mustață and K. E. Smith, [*Discreteness and rationality of F-thresholds*](https://arxiv.org/pdf/math/0607660v2), arXiv:math/0607660v2 (1 May 2007), §2.1, Lemma 2.4(1)–(2) and its proof, p. 4.
