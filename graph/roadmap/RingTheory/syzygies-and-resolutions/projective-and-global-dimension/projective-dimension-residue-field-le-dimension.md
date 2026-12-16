# Projective dimension of the residue field is at most the dimension

Let $R$ be a [Noetherian ring](../../noetherian-and-artinian-rings/noetherian-ring.md) and a [local ring](../../local-rings/local-rings-and-residue-fields/local-ring.md) with [residue field](../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md) $\kappa$. Suppose $\kappa$ has finite [projective dimension](projective-dimension.md) $n$ as an $R$-[module](../../../Algebra/modules/module.md). Then the [dimension](../../local-rings/krull-dimension/krull-dimension.md) satisfies $\dim(R) \geq n$.

## Depends on

- [Module over a semiring](../../../Algebra/modules/module.md)
- [Noetherian ring](../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Local ring](../../local-rings/local-rings-and-residue-fields/local-ring.md)
- [Residue field of a local ring](../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)
- [Projective dimension of an object](projective-dimension.md)
- [Krull dimension of a commutative semiring](../../local-rings/krull-dimension/krull-dimension.md)

## Proof depends on

- [The depth of a nonzero finitely generated module over a Noetherian local ring is at most its dimension](../../local-rings/depth-and-regular-sequences/depth-at-most-dimension.md)

## Expansion

- Prove that $\kappa$ has a resolution of length $n$ by finite [free modules](../../../LinearAlgebra/bases-and-dimension/free-module.md) (The Stacks Project, Lemma 10.109.7, tag 0CXF).
- Prove that the maps in that resolution have image in $\mathfrak m$ times their targets (The Stacks Project, Lemma 10.102.2, tag 00MT).
- Prove that a complex of finite free modules over a Noetherian local ring is exact if and only if the ranks and the depths of the ideals of minors of its maps satisfy the Buchsbaum-Eisenbud conditions (The Stacks Project, Proposition 10.102.9, tag 00N1).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.110 (Regular rings and global dimension), Lemma 10.110.4, <https://stacks.math.columbia.edu/tag/00OB>.
