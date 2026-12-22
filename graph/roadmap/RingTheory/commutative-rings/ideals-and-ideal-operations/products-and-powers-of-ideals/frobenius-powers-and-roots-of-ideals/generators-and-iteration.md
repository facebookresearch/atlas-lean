# Generators and iteration of Frobenius powers

Let $R$ be a regular $F$-finite commutative ring of prime characteristic $p$, and set $q=p^e$ for $e\geq1$. If $J=(u_1,\ldots,u_t)$, then $J^{[q]}=(u_1^q,\ldots,u_t^q)$. For $q'=p^{e'}$ with $e'\geq1$, applying first the $q$th and then the $q'$th Frobenius power gives

$$(J^{[q]})^{[q']}=J^{[qq']}.$$

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../ideal.md)
- [Frobenius power of an ideal](bracket-power.md)

## Proof depends on

- [Frobenius power of an ideal](bracket-power.md)
- [The Frobenius power endomorphism](../../../../../Algebra/rings-and-fields/frobenius-endomorphism-basics/power-endomorphism.md)
- [Taking a Frobenius power term by term in a finite sum](../../../../../Algebra/rings-and-fields/frobenius-endomorphism-basics/finite-sums.md)
- [Adding iteration indices composes the Frobenius endomorphisms](../../../../../Algebra/rings-and-fields/frobenius-endomorphism-basics/composition.md)
- [Extension of a left ideal given by generators](../../../extension-and-contraction-of-ideals/extension-of-a-left-ideal-given-by-generators.md)
- [Extending a left ideal along a composite](../../../../valuation-rings/henselian-pairs-and-change-of-ideal/ideal-extension-along-a-composite.md)

## Expansion

The proof inputs are additivity of the Frobenius iterate on finite sums and its multiplicativity on a product of a scalar with an ideal generator.

- Prove that for a commutative semiring $R$ with identity and exponential characteristic $p$, the Frobenius map $F_R \colon R \to R$, $x \mapsto x^p$, is a unital semiring homomorphism ([The Frobenius power endomorphism](../../../../../Algebra/rings-and-fields/frobenius-endomorphism-basics/power-endomorphism.md)).
- Prove that for a commutative semiring $R$ with identity and exponential characteristic $p$, any finite subset $T$ of an index set $I$, any function $b \colon I \to R$, and any integer $n \ge 0$, $\bigl(\sum_{j \in T} b(j)\bigr)^{p^n} = \sum_{j \in T} b(j)^{p^n}$ ([Taking a Frobenius power term by term in a finite sum](../../../../../Algebra/rings-and-fields/frobenius-endomorphism-basics/finite-sums.md)).
- Prove that for a commutative semiring $R$ with identity and exponential characteristic $p$, the semiring endomorphisms $F_j \colon R \to R$, $x \mapsto x^{p^j}$ ($j \ge 0$), satisfy $F_{m + n} = F_m \circ F_n$ for all nonnegative integers $m, n$ ([Adding iteration indices composes the Frobenius endomorphisms](../../../../../Algebra/rings-and-fields/frobenius-endomorphism-basics/composition.md)).
- Extension of a generated ideal along a Frobenius iterate.
- Successive extensions along two Frobenius iterates.

## Related results

- [Taking a Frobenius power term by term in a finite sum](https://github.com/facebookresearch/atlas-lean/blob/a3528b67432abc566e98f4edc85fb6cafedb788c/graph/roadmap/Algebra/rings-and-fields/frobenius-endomorphism-basics/finite-sums.md)
- [Adding iteration indices composes the Frobenius endomorphisms](https://github.com/facebookresearch/atlas-lean/blob/a3528b67432abc566e98f4edc85fb6cafedb788c/graph/roadmap/Algebra/rings-and-fields/frobenius-endomorphism-basics/composition.md)

## Sources

- M. Blickle, M. Mustață and K. E. Smith, [*Discreteness and rationality of F-thresholds*](https://arxiv.org/pdf/math/0607660v2), arXiv:math/0607660v2 (1 May 2007), §2, identities in the paragraph defining bracket powers, p. 3.
