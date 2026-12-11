# A reduced ring embeds into the fields at its minimal primes

Let $R$ be a reduced commutative ring with identity, so its only nilpotent element
is zero. For each minimal prime $\mathfrak p$ of $R$, the localization $R_{\mathfrak p}$
is a field. The simultaneous localization map

$$
R\longrightarrow\prod_{\mathfrak p\in\operatorname{Min}(R)}R_{\mathfrak p},
\qquad x\longmapsto(x/1)_{\mathfrak p},
$$

is injective. The product is indexed by all minimal primes, with no finiteness
assumption on that set.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../ideal.md)
- [Field](../../../Algebra/rings-and-fields/field.md)
- [Local ring](../../local-rings/local-rings-and-residue-fields/local-ring.md)
- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../ideals-and-constructions/localization-of-ideals-and-submodules/localization-prime-correspondence.md)

## Proof depends on

- [The radical of an ideal localized at a minimal prime over it](localized-radical.md)
- [The radical of an ideal is the intersection of the prime ideals containing it](../products-and-powers-of-ideals/radical-intersection-primes.md)

## Expansion

The statement uses the product of an arbitrary family of rings, which has no statement page yet.

## Sources

- The Stacks Project Authors, [Tag 00EW](https://stacks.math.columbia.edu/tag/00EW), parts (1)–(2), and proof; [pinned source](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex#L4559-L4585).
- The Stacks Project Authors, [Tag 00EU](https://stacks.math.columbia.edu/tag/00EU), local rings at minimal primes; the field assertion assumes reducedness; [pinned source](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex#L4542-L4557).
- The Stacks Project Authors, [Tag 00E0](https://stacks.math.columbia.edu/tag/00E0), part (7), the radical as an intersection of primes; [pinned source](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex#L2987-L3005).
