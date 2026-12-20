# The ring map to the henselization of a pair is flat

Let $A$ be a commutative ring with identity, $I$ any ideal, and $(A^h,I^h)$ the henselization of $(A,I)$. The structural homomorphism $A\to A^h$ is flat: $A^h$ is flat as an $A$-module via this map. Neither Noetherianity of $A$ nor finite generation of $I$ is a hypothesis.

## Depends on

- [Maps of rings with chosen ideals](maps-of-pairs.md)
- [The universal property defining henselization along an ideal](universal-map-of-pairs.md)
- [Ideal criterion for flatness of a module over a commutative ring](../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/flatness-ideal-criterion.md)

## Proof depends on

- [Constructing the henselization as a filtered colimit of rings](filtered-colimit-construction.md)
- [The category of étale neighborhoods of the closed fibre is filtered](filtered-neighborhoods.md)
- [Étale neighborhoods that preserve the quotient by the ideal](etale-neighborhoods.md)
- [Ideal criterion for flatness of a module over a commutative ring](../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/flatness-ideal-criterion.md)
- [Tensoring with a flat module preserves exactness](../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/tensor-with-a-flat-module-preserves-exactness.md)
- [Étale morphisms of schemes](../../../AlgebraicGeometry/schemes-and-morphisms/etale-smooth-and-unramified-morphisms/etale-morphism-of-schemes.md)

## Expansion

Stacks Lemma 15.12.2 uses flatness of each étale stage (Tag 00U2) and preservation of flatness under filtered colimits (Tag 05UT). These two ring/module facts are required; flatness of an adic completion is not a substitute.

## Related results

- [Étale algebra over a commutative ring](https://github.com/facebookresearch/atlas-lean/blob/5bb65a28233edf84873b13f38951b158a86fe5d6/graph/roadmap/RingTheory/algebras-and-differentials/etale-unramified-and-quasi-finite-algebras/etale-algebra.md)
- [The ring of stage representatives in a filtered colimit](https://github.com/facebookresearch/atlas-lean/blob/df367f3bcfa625d8eb72448e1959f9d3403c83e8/graph/roadmap/Algebra/categories-of-algebraic-structures/rings-and-algebras/filtered-direct-limits-of-rings/ring-of-stage-representatives.md)

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [More on Algebra, Lemma 15.12.2 and proof](https://stacks.math.columbia.edu/tag/0AGU).
- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Algebra, properties of étale ring maps, flatness clause](https://stacks.math.columbia.edu/tag/00U2).
- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Algebra, directed colimits of flat modules are flat](https://stacks.math.columbia.edu/tag/05UT).
