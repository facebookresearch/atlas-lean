# The prime spectrum of the total ring of fractions

Let $R$ be a commutative ring with identity and finitely many minimal prime ideals $\mathfrak p_1,\ldots,\mathfrak p_t$, listed without repetition. Assume their union is precisely the set of elements $s\in R$ for which $sr=0$ for some nonzero $r\in R$. Let $S$ be the complement of this union, let $Q(R)=S^{-1}R$, and let $\lambda\colon R\to Q(R)$ be the localization map $a\mapsto a/1$.

Write $\operatorname{Spec}(A)$ for the set of prime ideals of a commutative ring $A$ with the Zariski topology: for each ideal $I$ of $A$, the primes containing $I$ form a closed set, and these are all the closed sets. Contraction along $\lambda$, sending a prime ideal $\mathfrak q$ of $Q(R)$ to $\lambda^{-1}(\mathfrak q)$, is a bijection from $\operatorname{Spec}(Q(R))$ onto $\{\mathfrak p_1,\ldots,\mathfrak p_t\}$. The space $\operatorname{Spec}(Q(R))$ is discrete. In particular, if $t=0$, it is empty.

## Depends on

- [Commutative ring with identity](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../ideals-and-ideal-operations/ideal.md)
- [Prime ideal of a commutative ring](../ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)
- [Total Quotient](../../../Algebra/not-yet-classified/perfect-torsion-determinants/total-quotient.md)

## Proof depends on

- [Prime avoidance](../ideals-and-ideal-operations/prime-ideals-and-radicals/prime-avoidance.md)
- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../ideals-and-constructions/localization-of-rings-and-modules/localization-of-ideals-and-submodules/localization-prime-correspondence.md)

## Sources

- The Stacks Project Authors, *The Stacks Project* (2026 online edition), [Lemma 10.25.4, Tag 02LX](https://stacks.math.columbia.edu/tag/02LX), proof, from the prime-avoidance step through the identification of the spectrum as a finite discrete space.
- The Stacks Project Authors, *The Stacks Project* (2026 online edition), [Lemma 10.15.2, Tag 00DS](https://stacks.math.columbia.edu/tag/00DS), prime avoidance.
- The Stacks Project Authors, *The Stacks Project* (2026 online edition), [Example 10.9.8, Tag 02C5](https://stacks.math.columbia.edu/tag/02C5), definition of the total ring of fractions.
