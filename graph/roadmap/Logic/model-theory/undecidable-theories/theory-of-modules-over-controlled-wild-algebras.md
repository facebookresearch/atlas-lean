# The theory of modules over a finitely controlled wild algebra is undecidable

For a finite-dimensional algebra over a countable, recursively given field that is finitely controlled wild, no algorithm decides which first-order sentences in the language of its modules hold in some module.

**Setting.** Let $k$ be a field and $R$ a finite-dimensional $k$-algebra; $\mathrm{mod}\text{-}R$ is the category of finitely generated right $R$-modules and $\mathrm{fin}\text{-}S$ the category of finite-dimensional right modules over a $k$-algebra $S$. A faithful exact functor $F:\mathrm{fin}\text{-}S\to\mathrm{mod}\text{-}R$ is a *controlled representation embedding* if there is a full subcategory $\mathcal C$ of $\mathrm{mod}\text{-}R$, closed under direct sums and direct summands, such that for all $M,N\in\mathrm{fin}\text{-}S$

$$
\mathrm{Hom}_R(FM,FN)=F\,\mathrm{Hom}_S(M,N)\oplus\mathrm{Hom}_R(FM,FN)_{\mathcal C},\qquad\mathrm{Hom}_R(FM,FN)_{\mathcal C}\subseteq\mathrm{rad}\,\mathrm{Hom}_R(FM,FN),
$$

where $\mathrm{Hom}_R(FM,FN)_{\mathcal C}$ consists of the morphisms factoring through an object of $\mathcal C$; it is *finitely controlled* if $\mathcal C$ can be taken to be $\mathrm{add}(C)$ for a single module $C$. The algebra $R$ is *finitely controlled wild* if there is a finitely controlled representation embedding $\mathrm{fin}\text{-}k\langle X,Y\rangle\to\mathrm{mod}\text{-}R$ from the finite-dimensional modules over the free algebra on two generators. The *theory of $\mathrm{Mod}\text{-}R$* is the set of first-order sentences in the language of right $R$-modules (addition, zero and a unary function symbol for each $r \in R$) true in every right $R$-module. Since $k$ is countable and recursively given and $R$ is finite-dimensional, the elements of $R$, and hence the sentences, are coded by finite data (coordinates in a fixed $k$-basis of $R$), so the decision problem is well posed; this coding is the page's own gloss, not the source's.

**Theorem (Gregory and Prest).** Let $k$ be a countable recursively given field and $R$ a finitely controlled wild $k$-algebra. Then the theory of $\mathrm{Mod}\text{-}R$ is undecidable.

When $k$ is algebraically closed, every local wild $k$-algebra and every wild $k$-algebra with square-zero radical is finitely controlled wild, so the theorem applies to them; the source leaves open whether it extends to all wild algebras.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Linear map](../../../Algebra/modules/linear-map.md)
- [Computable subfields](../../../Algebra/polynomials/difference-equations-in-sequences/computable-subfields.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Module over a semiring](../../../Algebra/modules/module.md)
- [Controlled representation embedding](controlled-representation-embedding.md)
- [Finitely controlled wild algebra](finitely-controlled-wild-algebra.md)

## Proof depends on

- [Finitely controlled embeddings are reversed by interpretation functors](finitely-controlled-embeddings-are-reversed-by-interpretation-functors.md)

## Expansion

- Define the path algebra $S$ over $k$ of the quiver with two vertices $1,2$ and three arrows $\alpha_1,\alpha_2,\alpha_3$ from $1$ to $2$: the five-dimensional $k$-algebra with basis $e_1,e_2,\alpha_1,\alpha_2,\alpha_3$, where $e_1,e_2$ are orthogonal idempotents with $e_1+e_2=1$, $e_1\alpha_i=\alpha_i=\alpha_ie_2$, and every other product of two basis elements is $0$ (used without proof in Gregory and Prest, 2015, arXiv:1411.3221v2, proof of Corollary 4.7).
- Prove that, for a countable recursively given field $k$, the theory of modules over the path algebra $S$ of the quiver with two vertices and three arrows from the first vertex to the second is undecidable (used without proof in Gregory and Prest, 2015, arXiv:1411.3221v2, proof of Corollary 4.7, citing M. Prest, *Model Theory and Modules*, 1988, §17.3).
- Prove that every finitely controlled wild finite-dimensional algebra $R$ has a finitely controlled representation embedding from the modules over the path algebra $S$ of the quiver with two vertices and three arrows from the first vertex to the second (used without proof in Gregory and Prest, 2015, arXiv:1411.3221v2, Section 4, citing Y. Han, *Controlled wild algebras*, 2001, Lemma 2.4).
- Prove that an interpretation [functor](../../../CategoryTheory/categories-and-functors/functor.md) $I:\mathrm{Mod}\text{-}R\to\mathrm{Mod}\text{-}S$ induces an effective translation of each sentence $\sigma$ in the language of $S$-modules into a sentence $\sigma'$ in the language of $R$-modules such that an $R$-module $N$ satisfies $\sigma'$ if and only if $IN$ satisfies $\sigma$ (used without proof in Gregory and Prest, 2015, arXiv:1411.3221v2, proof of Corollary 4.7).

## Sources

- L. Gregory and M. Prest, "Representation embeddings, interpretation functors and controlled wild algebras", *Journal of the London Mathematical Society* 94(3), pp. 747–766, 2016, doi:[10.1112/jlms/jdw055](https://doi.org/10.1112/jlms/jdw055); read in arXiv:1411.3221v2 ([arXiv](https://arxiv.org/abs/1411.3221v2)), whose numbering is used: the definitions opening Section 4 (controlled representation embeddings and controlled wild algebras), Corollary 4.7 with its proof, and the remark after it on examples.
- M. Prest, *Model Theory and Modules*, London Mathematical Society Lecture Note Series 130, Cambridge University Press, 1988, §17.3.
- Y. Han, "Controlled wild algebras", *Proceedings of the London Mathematical Society* (3) 83(2), pp. 279–298, 2001, Lemma 2.4.
- arXiv:1411.3221v2 (2015), read; published as L. Gregory and M. Prest, *Journal of the London Mathematical Society* 94(3), pp. 747–766, 2016.
