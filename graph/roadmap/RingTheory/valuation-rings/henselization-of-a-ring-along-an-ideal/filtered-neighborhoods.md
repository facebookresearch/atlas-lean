# The category of étale neighborhoods of the closed fibre is filtered

Let $(A,I)$ be a pair and let $\mathcal N(A,I)$ consist of étale $A$-algebras inducing an isomorphism on reduction modulo $I$, with $A$-algebra maps as arrows. This category is filtered: it has an object; for any two objects there are arrows from both into a third; and for parallel arrows $u,v:B\to C$ there is an arrow $w:C\to D$ in the same category with $w\circ u=w\circ v$.

## Depends on

- [Étale neighborhoods that preserve the quotient by the ideal](etale-neighborhoods.md)
- [Maps of rings with chosen ideals](maps-of-pairs.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Category](../../../CategoryTheory/categories-and-functors/category.md)

## Proof depends on

- [Étale neighborhoods that preserve the quotient by the ideal](etale-neighborhoods.md)
- [Universal-property criterion for a pushout square of algebras](../../algebras-and-differentials/tensor-products-and-base-change-of-algebras/is-pushout-of-forall-exists-unique-alg-h.md)
- [Scalar extension and restriction of commutative algebras](../../../Algebra/categories-of-algebraic-structures/rings-and-algebras/extend-restrict-scalars-adj.md)
- [Étale morphisms of schemes](../../../AlgebraicGeometry/schemes-and-morphisms/etale-smooth-and-unramified-morphisms/etale-morphism-of-schemes.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [The tensor product of two étale neighborhoods is a common refinement](tensor-product-common-refinement.md)
- [Parallel maps of étale neighborhoods have an étale coequalizer](etale-coequalizer-of-parallel-maps.md)

## Expansion

In the filteredness paragraph of Stacks Project Lemma 15.12.1, the identity $A\to A$ supplies an object, the tensor product supplies a common refinement, and the coequalizer $C\to D$ identifies the parallel arrows. Étaleness of $D$ over $A$ is not enough: to use $C\to D$ as an arrow in $\mathcal N(A,I)$, it remains to verify that the canonical map $A/I\to D/ID$ is an isomorphism.

## Related results

- [Étale algebra over a commutative ring](https://github.com/facebookresearch/atlas-lean/blob/5bb65a28233edf84873b13f38951b158a86fe5d6/graph/roadmap/RingTheory/algebras-and-differentials/etale-unramified-and-quasi-finite-algebras/etale-algebra.md)

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [More on Algebra, Lemma 15.12.1, including its proof](https://stacks.math.columbia.edu/tag/0A02).
- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Categories, definition of a filtered category](https://stacks.math.columbia.edu/tag/002V).
- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Algebra, properties of étale ring maps](https://stacks.math.columbia.edu/tag/00U2).
- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Algebra, maps between étale algebras](https://stacks.math.columbia.edu/tag/00U7).
