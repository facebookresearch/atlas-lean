# Local decomposition for finitely many maximal ideals and a nil Jacobson radical

Let $R$ be a commutative ring with identity and list its distinct maximal ideals as $\mathfrak m_1,\ldots,\mathfrak m_n$. Assume each element of their intersection, the Jacobson radical, has a positive power equal to zero. The localization maps then give a ring isomorphism

$$
R \cong R_{\mathfrak m_1} \times \cdots \times R_{\mathfrak m_n},
$$

where $R_{\mathfrak m_i}$ is the localization of $R$ at the multiplicative set $R \setminus \mathfrak m_i$. Moreover every prime ideal of $R$ is maximal. The case $n = 0$ is the zero ring, which is the empty product.

## Remarks

- [The Jacobson radical of an Artinian ring is nilpotent](artinian-jacobson-radical-nilpotent.md), and [A commutative Artinian ring has finitely many maximal ideals](artinian-finitely-many-maximal.md); the Stacks Project combines this lemma with those two results to show that an Artinian ring is the product of its localizations at its maximal ideals (Lemma 10.53.6).

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../commutative-rings/ideal.md)
- [Localization of a module at a multiplicatively closed subset](../../../Algebra/modules/module-localization.md)

## Proof depends on

- [The radical of an ideal is the intersection of the prime ideals containing it](../../commutative-rings/products-and-powers-of-ideals/radical-intersection-primes.md)

## Sources

- The Stacks Project, version 58aa526 (10 December 2026), Lemma 10.53.5, <https://stacks.math.columbia.edu/tag/00JA>; locally nilpotent ideals are defined in Definition 10.32.1, <https://stacks.math.columbia.edu/tag/00IL>.
