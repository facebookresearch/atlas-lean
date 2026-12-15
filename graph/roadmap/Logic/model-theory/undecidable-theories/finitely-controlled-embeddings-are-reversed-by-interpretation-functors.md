# Finitely controlled embeddings are reversed by interpretation functors

Let $k$ be a [field](../../../Algebra/rings-and-fields/field.md). Let $S$ and $R$ be [finite-dimensional](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md) $k$-algebras. Let $F:\mathrm{Mod}\text{-}S\to\mathrm{Mod}\text{-}R$ be such that its restriction to $\mathrm{mod}\text{-}S$ is a finitely [controlled representation embedding](controlled-representation-embedding.md), controlled by $\mathcal C\subseteq\mathrm{mod}\text{-}R$. Then there is an interpretation [functor](../../../CategoryTheory/categories-and-functors/functor.md) $I:\mathrm{Mod}\text{-}R\to\mathrm{Mod}\text{-}S$ such that $IFM\cong M$ for all $S$-[modules](../../../Algebra/modules/module.md) $M$. More generally, the same conclusion holds for a $\mathcal C$-[controlled representation embedding](controlled-representation-embedding.md) of the form $F=-\otimes_S B_R$ for a bimodule ${}_S B_R$, provided $B_R$ has a $\mathcal C$-preenvelope in $\mathrm{mod}\text{-}R$. Here $\mathrm{Mod}\text{-}S$ and $\mathrm{Mod}\text{-}R$ are the categories of all right $S$- and $R$-modules. The categories $\mathrm{mod}\text{-}S$ and $\mathrm{mod}\text{-}R$ are the subcategories of [finitely generated](../../../RingTheory/modules/finitely-generated-module.md) modules.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Module over a semiring](../../../Algebra/modules/module.md)
- [Finitely generated module](../../../RingTheory/modules/finitely-generated-module.md)
- [Controlled representation embedding](controlled-representation-embedding.md)
- [Functor](../../../CategoryTheory/categories-and-functors/functor.md)

## Proof depends on

- [Add-preenvelope of a finitely generated module](add-preenvelope-of-a-finitely-generated-module.md)

## Expansion

- Define an interpretation functor from a definable category to a module category (Gregory and Prest, Section 3).
- Define $S$-$R$-bimodules ${}_S B_R$ (used without definition in Gregory and Prest, Theorem 4.3).
- Define the tensor product functor $-\otimes_S B_R:\mathrm{Mod}\text{-}S\to\mathrm{Mod}\text{-}R$ of an $S$-$R$-bimodule (used without definition in Gregory and Prest, Theorem 4.3).
- Define a $\mathcal C$-preenvelope (used without definition in Gregory and Prest, Theorem 4.3).
- Define Morita equivalences between module categories (used without definition in Gregory and Prest, Remark 4.1).
- Define restriction of scalars along a ring homomorphism (used without definition in Gregory and Prest, Remark 4.1).
- Prove that if ${}_S B_R$ is a bimodule with ${}_S B$ a finitely generated projective generator then $-\otimes_S B_R$ factors as a Morita equivalence followed by restriction of scalars (used without proof in Gregory and Prest, Remark 4.1, citing Prest, "Representation embeddings and the Ziegler spectrum").
- Prove that if $-\otimes_S B_R$ is a representation embedding controlled by $\mathcal C$ and factors as a Morita equivalence $H$ followed by restriction of scalars $G$, then $G$ is controlled by $\mathcal C$ (stated without proof in Gregory and Prest, Remark 4.1).
- Prove that for restriction of scalars from $S$ to a subring $R$ controlled by $\mathcal C$, the decomposition $\mathrm{Hom}_R(M,N)=\mathrm{Hom}_S(M,N)\oplus\mathrm{Hom}_R(M,N)_{\mathcal C}$ holds for every finite-dimensional $S$-module $M$ and every $S$-module $N$ (Gregory and Prest, Remark 4.1).
- Prove that Morita equivalences are interpretation functors (used without proof in Gregory and Prest, proof of Theorem 4.3, citing Point and Prest, 1.1).
- Prove that for a surjection of rings $R\to R'$ the inclusion of $\mathrm{Mod}\text{-}R'$ into $\mathrm{Mod}\text{-}R$ is an interpretation functor (used without proof in Gregory and Prest, proof of Theorem 4.3).
- Prove that the $\varinjlim$-commuting extension to $\mathrm{Mod}\text{-}R$ of a finitely presented functor on $\mathrm{mod}\text{-}R$ is pp-definable (used without proof in Gregory and Prest, proof of Theorem 4.3, citing Prest, *Purity, Spectra and Localisation*, 10.2.43).
- Prove that every endomorphism of a finitely presented functor in the functor category is pp-definable (used without proof in Gregory and Prest, proof of Theorem 4.3, citing Prest, *Purity, Spectra and Localisation*, Theorem 10.2.30).

## Sources

- L. Gregory and M. Prest, "Representation embeddings, interpretation functors and controlled wild algebras", *Journal of the London Mathematical Society* 94(3), pp. 747–766, 2016, doi:[10.1112/jlms/jdw055](https://doi.org/10.1112/jlms/jdw055); read in arXiv:1411.3221v2 ([arXiv](https://arxiv.org/abs/1411.3221v2)), whose numbering is used: Theorem 4.3 with its proof.
- M. Prest, "Representation embeddings and the Ziegler spectrum", *Journal of Pure and Applied Algebra* 113(3), pp. 315–323, 1996.
- F. Point and M. Prest, "Decidability for theories of modules", *Journal of the London Mathematical Society* (2) 38(2), pp. 193–206, 1988, 1.1.
- M. Prest, *Purity, Spectra and Localisation*, Encyclopedia of Mathematics and its Applications 121, Cambridge University Press, 2009, 10.2.43 and Theorem 10.2.30.
