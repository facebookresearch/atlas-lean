# The total ring of fractions as a product of minimal-prime localizations

Let $R$ be a commutative ring with identity, and let $\mathfrak p_1,\ldots,\mathfrak p_t$ be its distinct minimal prime ideals, with $t$ finite. Assume that their union is exactly the set of zero divisors of $R$, where $s$ is a zero divisor if $sr=0$ for some nonzero $r\in R$. Let $S$ be the set of nonzerodivisors, and write $Q(R)=S^{-1}R$ for the total ring of fractions. For each $i$, write $R_{\mathfrak p_i}=(R\setminus\mathfrak p_i)^{-1}R$ for the localization at $\mathfrak p_i$.

Since $S\subseteq R\setminus\mathfrak p_i$ for every $i$, the localization maps induce a canonical ring homomorphism

$$
Q(R)\longrightarrow\prod_{i=1}^{t}R_{\mathfrak p_i},\qquad a/s\longmapsto (a/s)_{i=1}^{t}.
$$

This homomorphism is an isomorphism. If $t=0$, the product is the zero ring.

## Depends on

- [Commutative ring with identity](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../ideals-and-ideal-operations/ideal.md)
- [Prime ideal of a commutative ring](../ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)
- [Total Quotient](../../../Algebra/not-yet-classified/perfect-torsion-determinants/total-quotient.md)
- [Finite products of commutative rings](finite-products-of-rings.md)

## Proof depends on

- [The prime spectrum of the total ring of fractions](total-fraction-spectrum.md)
- [Product decompositions and idempotents](../../ideals-and-constructions/products-of-rings-and-fields/ring-product-iff-nontrivial-idempotent.md)

## Sources

- The Stacks Project Authors, *The Stacks Project* (2026 online edition), [Lemma 10.25.4, Tag 02LX](https://stacks.math.columbia.edu/tag/02LX), statement and proof of the canonical decomposition.
- The Stacks Project Authors, *The Stacks Project* (2026 online edition), [Example 10.9.8, Tag 02C5](https://stacks.math.columbia.edu/tag/02C5), localizations at prime ideals and at the nonzerodivisors.
- The Stacks Project Authors, *The Stacks Project* (2026 online edition), [Lemma 10.24.3, Tag 00EM](https://stacks.math.columbia.edu/tag/00EM), the disjoint-open decomposition invoked in the proof of Lemma 10.25.4.
