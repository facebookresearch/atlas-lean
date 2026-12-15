# Generators and iteration of Frobenius powers

Let $R$ be a regular $F$-finite commutative ring of prime characteristic $p$, and set $q=p^e$ for $e\geq1$. If $J=(u_1,\ldots,u_t)$, then $J^{[q]}=(u_1^q,\ldots,u_t^q)$. For $q'=p^{e'}$ with $e'\geq1$, applying first the $q$th and then the $q'$th Frobenius power gives

$$(J^{[q]})^{[q']}=J^{[qq']}.$$

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../ideal.md)
- [Frobenius power of an ideal](bracket-power.md)

## Proof depends on

- [Frobenius power of an ideal](bracket-power.md)

## Expansion

- Prove that in a commutative ring of prime characteristic $p$, for $q=p^e$ and elements $a_1,\ldots,a_t,u_1,\ldots,u_t$, one has $\bigl(\sum_i a_iu_i\bigr)^q=\sum_i a_i^q u_i^q$ (used without proof in Blickle, Mustață and Smith, §2, p. 3).

## Related results

- [Taking a Frobenius power term by term in a finite sum](https://github.com/facebookresearch/atlas-lean/blob/a3528b67432abc566e98f4edc85fb6cafedb788c/graph/roadmap/Algebra/rings-and-fields/frobenius-endomorphism-basics/finite-sums.md)
- [Adding iteration indices composes the Frobenius endomorphisms](https://github.com/facebookresearch/atlas-lean/blob/a3528b67432abc566e98f4edc85fb6cafedb788c/graph/roadmap/Algebra/rings-and-fields/frobenius-endomorphism-basics/composition.md)

## Sources

- M. Blickle, M. Mustață and K. E. Smith, [*Discreteness and rationality of F-thresholds*](https://arxiv.org/pdf/math/0607660v2), arXiv:math/0607660v2 (1 May 2007), §2, identities in the paragraph defining bracket powers, p. 3.
