# Finitely controlled embeddings are reversed by interpretation functors

Let $k$ be a [field](../../../Algebra/rings-and-fields/field.md). Let $S$ and $R$ be [finite-dimensional](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md) $k$-algebras. Let $F:\mathrm{Mod}\text{-}S\to\mathrm{Mod}\text{-}R$ be such that its restriction to $\mathrm{mod}\text{-}S$ is a finitely [controlled representation embedding](controlled-representation-embedding.md), controlled by $\mathcal C\subseteq\mathrm{mod}\text{-}R$. Then there is an interpretation functor $I:\mathrm{Mod}\text{-}R\to\mathrm{Mod}\text{-}S$ such that $IFM\cong M$ for all $S$-[modules](../../../Algebra/modules/module.md) $M$. More generally, the same conclusion holds for a $\mathcal C$-[controlled representation embedding](controlled-representation-embedding.md) of the form $F=-\otimes_S B_R$ for a bimodule ${}_S B_R$, provided $B_R$ has a $\mathcal C$-preenvelope in $\mathrm{mod}\text{-}R$. Here $\mathrm{Mod}\text{-}S$ and $\mathrm{Mod}\text{-}R$ are the categories of all right $S$- and $R$-modules. The categories $\mathrm{mod}\text{-}S$ and $\mathrm{mod}\text{-}R$ are the subcategories of [finitely generated](../../../RingTheory/modules/finitely-generated-module.md) modules.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Module over a semiring](../../../Algebra/modules/module.md)
- [Finitely generated module](../../../RingTheory/modules/finitely-generated-module.md)
- [Controlled representation embedding](controlled-representation-embedding.md)

## Proof depends on

- [Add-preenvelope of a finitely generated module](add-preenvelope-of-a-finitely-generated-module.md)

## Expansion

- Define an interpretation functor (Section 3).
- Define a $\mathcal C$-preenvelope (Theorem 4.3).
- Prove that if ${}_S B_R$ is a bimodule with ${}_S B$ a finitely generated projective generator then $-\otimes_S B_R$ factors as a Morita equivalence followed by restriction of scalars (used without proof in arXiv:1411.3221v2, Remark 4.1, citing PreRepn).

## Sources

- L. Gregory and M. Prest, "Representation embeddings, interpretation functors and controlled wild algebras", *Journal of the London Mathematical Society* 94(3), pp. 747–766, 2016, doi:[10.1112/jlms/jdw055](https://doi.org/10.1112/jlms/jdw055); read in arXiv:1411.3221v2 ([arXiv](https://arxiv.org/abs/1411.3221v2)), whose numbering is used: Theorem 4.3 with its proof.
