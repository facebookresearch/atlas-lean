# A ring with finitely many maximal ideals and locally nilpotent Jacobson radical is the product of its localizations

Let $R$ be a commutative ring with identity that has only finitely many maximal ideals $\mathfrak m_1, \dots, \mathfrak m_n$, and suppose that its Jacobson radical $J = \mathfrak m_1 \cap \cdots \cap \mathfrak m_n$ is locally nilpotent: for every $x \in J$ there is an integer $k \ge 1$ with $x^k = 0$. Then $R$ is the product of its localizations at its maximal ideals,

$$
R \cong R_{\mathfrak m_1} \times \cdots \times R_{\mathfrak m_n},
$$

where $R_{\mathfrak m_i}$ is the localization of $R$ at the multiplicative set $R \setminus \mathfrak m_i$. Moreover every prime ideal of $R$ is maximal. The case $n = 0$ is the zero ring, which is the empty product.

## Remarks

- [The Jacobson radical of an Artinian ring is nilpotent](artinian-jacobson-radical-nilpotent.md), and [an Artinian ring has only finitely many maximal ideals](artinian-finitely-many-maximal.md); the Stacks Project combines this lemma with those two results to show that an Artinian ring is the product of its localizations at its maximal ideals (Lemma 10.53.6).

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../commutative-rings/ideal.md)
- [Localization of a module at a multiplicatively closed subset](../../../Algebra/modules/module-localization.md)

## Sources

- The Stacks Project, version 58aa526 (10 December 2026), Lemma 10.53.5, <https://stacks.math.columbia.edu/tag/00JA>; locally nilpotent ideals are defined in Definition 10.32.1, <https://stacks.math.columbia.edu/tag/00IL>.
