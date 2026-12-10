# Distinct maximal ideals are pairwise comaximal

As in the Stacks Project's conventions (Section 10.2, Tag 00AQ), rings are commutative with $1$, and the zero ring is allowed.

Let $R$ be a ring and let $\mathfrak m_1, \dots, \mathfrak m_r$ be pairwise distinct maximal ideals of $R$. Then they are [pairwise comaximal](comaximal-ideals.md): $\mathfrak m_a + \mathfrak m_b = R$ whenever $a \neq b$. In particular the [Chinese remainder theorem](chinese-remainder-theorem-for-rings.md) applies to them.

## Remarks

Mathlib states the case of two distinct maximal ideals of a commutative semiring, in the form that they are coprime, as [Ideal.isCoprime_of_isMaximal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Operations.lean#L718 "Ideal.isCoprime_of_isMaximal").

## Depends on

- [Comaximal ideals](comaximal-ideals.md)
- [Chinese remainder theorem for pairwise comaximal ideals](chinese-remainder-theorem-for-rings.md)

## Proof depends on

- [Sum, intersection and product of two ideals](sum-intersection-product-of-ideals.md)

## Sources

- The Stacks Project Authors, *The Stacks Project*, version ed88ff78 (Commutative Algebra chapter compiled 14 July 2026), Lemma 10.15.4 (Chinese remainder, Tag 00DT), https://stacks.math.columbia.edu/tag/00DT, part (2).
