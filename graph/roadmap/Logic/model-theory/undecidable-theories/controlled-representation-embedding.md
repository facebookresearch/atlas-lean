# Controlled representation embedding

Let $k$ be a [field](../../../Algebra/rings-and-fields/field.md). Let $S$ be a $k$-algebra, not necessarily finite-dimensional. Write $\mathrm{fin}\text{-}S$ for the category of [finite-dimensional](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md) right $S$-[modules](../../../Algebra/modules/module.md). Let $R$ be a finite-dimensional $k$-algebra. Write $\mathrm{mod}\text{-}R$ for the category of [finitely generated](../../../RingTheory/modules/finitely-generated-module.md) right $R$-modules. A faithful exact [functor](../../../CategoryTheory/categories-and-functors/functor.md) $F:\mathrm{fin}\text{-}S\to\mathrm{mod}\text{-}R$ is a controlled representation embedding if there is a full subcategory $\mathcal C$ of $\mathrm{mod}\text{-}R$, closed under direct sums and direct summands, such that for all $M,N\in\mathrm{fin}\text{-}S$

$$
\mathrm{Hom}_R(FM,FN)=F\,\mathrm{Hom}_S(M,N)\oplus\mathrm{Hom}_R(FM,FN)_{\mathcal C},
$$

$$
\mathrm{Hom}_R(FM,FN)_{\mathcal C}\subseteq\mathrm{rad}(\mathrm{Hom}_R(FM,FN)),
$$

where $\mathrm{Hom}_R(FM,FN)_{\mathcal C}$ is the set of morphisms from $FM$ to $FN$ factoring through an object of $\mathcal C$, the $\mathrm{Hom}$ spaces consist of [linear](../../../Algebra/modules/linear-map.md) maps, and for $X, Y \in \mathrm{mod}\text{-}R$, $\mathrm{rad}(\mathrm{Hom}_R(X,Y))$ is the set of $f \in \mathrm{Hom}_R(X,Y)$ such that $1_X - gf$ is invertible in $\mathrm{End}_R(X)$ for every $g \in \mathrm{Hom}_R(Y,X)$. In this case $F$ is controlled by $\mathcal C$, or $\mathcal C$-controlled. The functor $F$ is finitely controlled if it is controlled by $\mathrm{add}(C)$ for some $C\in\mathrm{mod}\text{-}R$, where $\mathrm{add}(C)$ is the full subcategory of $\mathrm{mod}\text{-}R$ whose objects are the direct summands of the finite direct sums $C^n$, $n \in \mathbb N$.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Linear map](../../../Algebra/modules/linear-map.md)
- [Module over a semiring](../../../Algebra/modules/module.md)
- [Finitely generated module](../../../RingTheory/modules/finitely-generated-module.md)
- [Functor](../../../CategoryTheory/categories-and-functors/functor.md)

## Proof depends on

None.

## Sources

- L. Gregory and M. Prest, "Representation embeddings, interpretation functors and controlled wild algebras", *Journal of the London Mathematical Society* 94(3), pp. 747–766, 2016, doi:[10.1112/jlms/jdw055](https://doi.org/10.1112/jlms/jdw055); read in arXiv:1411.3221v2 ([arXiv](https://arxiv.org/abs/1411.3221v2)), whose numbering is used: the definitions opening Section 4 (controlled representation embeddings).
