# Lower bound on the projective dimension of the residue field

Suppose $R$ is a [Noetherian ring](../../noetherian-and-artinian-rings/noetherian-ring.md) and a [local ring](../../local-rings/local-rings-and-residue-fields/local-ring.md) with [maximal ideal](../../commutative-rings/prime-ideals-and-radicals/maximal-ideal.md) $\mathfrak m$ and [residue field](../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md) $\kappa$. Then the [projective dimension](projective-dimension.md) of $\kappa$ as an $R$-[module](../../../Algebra/modules/module.md) is at least $\dim_\kappa \mathfrak m/\mathfrak m^2$.

## Depends on

- [Module over a semiring](../../../Algebra/modules/module.md)
- [Noetherian ring](../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Local ring](../../local-rings/local-rings-and-residue-fields/local-ring.md)
- [Residue field of a local ring](../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)
- [Projective dimension of an object](projective-dimension.md)
- [Maximal ideal](../../commutative-rings/prime-ideals-and-radicals/maximal-ideal.md)

## Proof depends on

- [Nakayama's lemma for maps onto a finite module](../../local-rings/nakayama-surjectivity-criterion.md)

## Expansion

- Prove that a module of finite projective dimension $d$ over a Noetherian local ring has a resolution of length $d$ by finite [free modules](../../../LinearAlgebra/bases-and-dimension/free-module.md) (The Stacks Project, Lemma 10.109.7, tag 0CXF).
- Prove that trivial summands can be removed from a finite free resolution, so that every map has image in $\mathfrak m$ times its target (The Stacks Project, Lemma 10.102.2, tag 00MT).
- Prove that a complex of free modules lifting the identity of $\kappa$ maps to any resolution of $\kappa$ (The Stacks Project, Lemma 10.71.4, tag 00LS).
- Prove that elements of $\mathfrak m$ whose images form a basis of $\mathfrak m/\mathfrak m^2$ generate $\mathfrak m$ (The Stacks Project, Lemma 10.20.1 (8), tag 00DV).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.110 (Regular rings and global dimension), Lemma 10.110.3, <https://stacks.math.columbia.edu/tag/00OA>.
