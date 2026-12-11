# The total ring of fractions as a product of minimal-prime localizations

Let $R$ be a commutative ring with identity and finitely many minimal primes
$\mathfrak p_1,\ldots,\mathfrak p_t$. Assume their union is the set of zero divisors
of $R$, that is, the elements $x$ for which $xy=0$ for some nonzero $y\in R$. Write
$Q(R)$ for the localization obtained by inverting every nonzerodivisor. The canonical
map is a ring isomorphism

$$
Q(R)\ \xrightarrow{\ \sim\ }\ \prod_{i=1}^{t} R_{\mathfrak p_i},
\qquad a/s\longmapsto (a/s)_{i=1}^{t}.
$$

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../ideal.md)
- [Total Quotient](../../../Algebra/not-yet-classified/perfect-torsion-determinants/total-quotient.md)
- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../ideals-and-constructions/localization-of-ideals-and-submodules/localization-prime-correspondence.md)

## Proof depends on

- [Detecting minimal primes of an extended ideal by contraction](localization.md)
- [Product decompositions and idempotents](../../ideals-and-constructions/products-of-rings-and-fields/ring-product-iff-nontrivial-idempotent.md)

## Expansion

The statement uses the product of finitely many rings, which has no statement page yet. The proof of Tag 02LX uses prime avoidance to see that a nonminimal prime is not contained in the union of the minimal primes; see [Prime avoidance](https://github.com/facebookresearch/atlas-lean/blob/21e84019b94bc2888ccce1566dab4c22ae0c9b00/graph/roadmap/RingTheory/commutative-rings/prime-ideals-and-radicals/prime-avoidance.md).

## Sources

- The Stacks Project Authors, [Tag 02LX](https://stacks.math.columbia.edu/tag/02LX), decomposition of the total ring of fractions and the canonical map; [pinned source](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex#L4611-L4638).
- The Stacks Project Authors, [Tag 02C5](https://stacks.math.columbia.edu/tag/02C5), example defining the total ring of fractions; [pinned source](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex#L1231-L1238).
- The Stacks Project Authors, [Tag 00DS](https://stacks.math.columbia.edu/tag/00DS), prime avoidance, used in the proof; [pinned source](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex#L2564-L2579).
- The Stacks Project Authors, [Tag 00EM](https://stacks.math.columbia.edu/tag/00EM), decomposition for a disjoint open partition of the spectrum, used in the proof; [pinned source](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex#L4385-L4392).
