# Finitely controlled embeddings are reversed by interpretation functors

Let $k$ be a [field](../../../Algebra/rings-and-fields/field.md). Let $S$ and $R$ be [finite-dimensional](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md) $k$-algebras. Let $F:\mathrm{Mod}\text{-}S\to\mathrm{Mod}\text{-}R$ be such that its restriction to $\mathrm{mod}\text{-}S$ is a finitely [controlled representation embedding](controlled-representation-embedding.md), controlled by $\mathcal C\subseteq\mathrm{mod}\text{-}R$. Then there is an interpretation [functor](../../../CategoryTheory/categories-and-functors/functor.md) $I:\mathrm{Mod}\text{-}R\to\mathrm{Mod}\text{-}S$ such that $IFM\cong M$ for all $S$-[modules](../../../Algebra/modules/module.md) $M$. More generally, the same conclusion holds for a $\mathcal C$-[controlled representation embedding](controlled-representation-embedding.md) of the form $F=-\otimes_S B_R$ for a bimodule ${}_S B_R$, provided $B_R$ has a $\mathcal C$-preenvelope in $\mathrm{mod}\text{-}R$. Here $\mathrm{Mod}\text{-}S$ and $\mathrm{Mod}\text{-}R$ are the categories of all right $S$- and $R$-modules. The categories $\mathrm{mod}\text{-}S$ and $\mathrm{mod}\text{-}R$ are the subcategories of [finitely generated](../../../RingTheory/modules/finitely-generated-module.md) modules.

A pp formula in the language of right $R$-modules is a formula $\exists \bar y\, \theta(\bar x, \bar y)$ with $\theta$ a finite conjunction of equations $\sum_i x_i r_i + \sum_j y_j r'_j = 0$, $r_i, r'_j \in R$. An interpretation functor $I:\mathrm{Mod}\text{-}R\to\mathrm{Mod}\text{-}S$ is given by pp formulas $\varphi(\bar x) \ge \psi(\bar x)$ in $m$ free variables and, for each $s \in S$, a pp formula $\rho_s(\bar x, \bar y)$ in $2m$ free variables, such that for every right $R$-module $N$ and every $s$ the rule $\bar a + \psi(N) \mapsto \bar b + \psi(N)$ for $\bar a, \bar b \in \varphi(N)$ with $(\bar a, \bar b) \in \rho_s(N)$ is a well-defined endomorphism of the [abelian group](../../../GroupTheory/group-basics/abelian-group.md) $\varphi(N)/\psi(N)$, and these endomorphisms make $\varphi(N)/\psi(N)$ a right $S$-module $IN$; a morphism $N \to N'$ is sent to the map it induces from $\varphi(N)/\psi(N)$ to $\varphi(N')/\psi(N')$.

A bimodule ${}_S B_R$ is an abelian group $B$ with a left $S$-module and a right $R$-module structure such that $(sb)r = s(br)$; its tensor product functor $-\otimes_S B_R:\mathrm{Mod}\text{-}S\to\mathrm{Mod}\text{-}R$ sends a right $S$-module $M$ to $M \otimes_S B$ with the right $R$-action $(m \otimes b)r = m \otimes br$. A $\mathcal C$-preenvelope of $B_R$ is a morphism $\Delta : B_R \to C_0$ with $C_0 \in \mathcal C$ such that every morphism from $B_R$ to an object of $\mathcal C$ factors as $h\Delta$.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Module over a semiring](../../../Algebra/modules/module.md)
- [Finitely generated module](../../../RingTheory/modules/finitely-generated-module.md)
- [Controlled representation embedding](controlled-representation-embedding.md)
- [Functor](../../../CategoryTheory/categories-and-functors/functor.md)
- [Abelian group](../../../GroupTheory/group-basics/abelian-group.md)

## Proof depends on

- [Add-preenvelope of a finitely generated module](add-preenvelope-of-a-finitely-generated-module.md)

## Expansion

- Define a Morita equivalence $\mathrm{Mod}\text{-}S\to\mathrm{Mod}\text{-}T$ as an additive functor that is an [equivalence of categories](../../../CategoryTheory/categories-and-functors/equivalence-of-categories.md) (used without proof in Gregory and Prest, 2015, arXiv:1411.3221v2, Remark 4.1).
- Define, for a ring homomorphism $\lambda : R \to T$, restriction of scalars $\mathrm{Mod}\text{-}T\to\mathrm{Mod}\text{-}R$, which makes a right $T$-module $N$ a right $R$-module by $n \cdot r = n\lambda(r)$ and leaves morphisms unchanged (used without proof in Gregory and Prest, 2015, arXiv:1411.3221v2, Remark 4.1).
- Prove that if ${}_S B_R$ is a bimodule with ${}_S B$ a finitely generated projective generator then $-\otimes_S B_R$ factors as a Morita equivalence followed by restriction of scalars (used without proof in Gregory and Prest, 2015, arXiv:1411.3221v2, Remark 4.1, citing Prest, "Representation embeddings and the Ziegler spectrum").
- Prove that if $-\otimes_S B_R$ is a representation embedding controlled by $\mathcal C$ and factors as a Morita equivalence $H$ followed by restriction of scalars $G$, then $G$ is controlled by $\mathcal C$ (stated without proof in Gregory and Prest, 2015, arXiv:1411.3221v2, Remark 4.1).
- Prove that for restriction of scalars from $S$ to a subring $R$ controlled by $\mathcal C$, the decomposition $\mathrm{Hom}_R(M,N)=\mathrm{Hom}_S(M,N)\oplus\mathrm{Hom}_R(M,N)_{\mathcal C}$ holds for every finite-dimensional $S$-module $M$ and every $S$-module $N$ (Gregory and Prest, 2015, arXiv:1411.3221v2, Remark 4.1).
- Prove that Morita equivalences are interpretation functors (used without proof in Gregory and Prest, 2015, arXiv:1411.3221v2, proof of Theorem 4.3, citing Point and Prest, 1.1).
- Prove that for a surjection of rings $R\to R'$ the inclusion of $\mathrm{Mod}\text{-}R'$ into $\mathrm{Mod}\text{-}R$ is an interpretation functor (used without proof in Gregory and Prest, 2015, arXiv:1411.3221v2, proof of Theorem 4.3).
- Prove that the $\varinjlim$-commuting extension to $\mathrm{Mod}\text{-}R$ of a finitely presented functor on $\mathrm{mod}\text{-}R$ is pp-definable (used without proof in Gregory and Prest, 2015, arXiv:1411.3221v2, proof of Theorem 4.3, citing Prest, *Purity, Spectra and Localisation*, 10.2.43).
- Prove that every endomorphism of a finitely presented functor in the functor category is pp-definable (used without proof in Gregory and Prest, 2015, arXiv:1411.3221v2, proof of Theorem 4.3, citing Prest, *Purity, Spectra and Localisation*, Theorem 10.2.30).

## Sources

- L. Gregory and M. Prest, "Representation embeddings, interpretation functors and controlled wild algebras", *Journal of the London Mathematical Society* 94(3), pp. 747–766, 2016, doi:[10.1112/jlms/jdw055](https://doi.org/10.1112/jlms/jdw055); read in arXiv:1411.3221v2 ([arXiv](https://arxiv.org/abs/1411.3221v2)), whose numbering is used: Theorem 4.3 with its proof.
- M. Prest, "Representation embeddings and the Ziegler spectrum", *Journal of Pure and Applied Algebra* 113(3), pp. 315–323, 1996.
- F. Point and M. Prest, "Decidability for theories of modules", *Journal of the London Mathematical Society* (2) 38(2), pp. 193–206, 1988, 1.1.
- M. Prest, *Purity, Spectra and Localisation*, Encyclopedia of Mathematics and its Applications 121, Cambridge University Press, 2009, 10.2.43 and Theorem 10.2.30.
- arXiv:1411.3221v2 (2015), read; published as L. Gregory and M. Prest, *Journal of the London Mathematical Society* 94(3), pp. 747–766, 2016.
