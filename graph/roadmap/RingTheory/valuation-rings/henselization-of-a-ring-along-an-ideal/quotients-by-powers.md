# Henselization preserves the quotients by powers of the ideal

For a commutative ring $A$ with identity and an ideal $I$, let $(A^h,I^h)$ be the henselization of the pair $(A,I)$. Its distinguished ideal is $I^h=IA^h$. For every nonnegative integer $n$ the map induced by the structural homomorphism is an isomorphism of rings

$$
 A/I^n\ \longrightarrow\ A^h/(I^n A^h).
$$

Here $I^n A^h$ is the extension of the $n$th power of the original ideal. The map is the canonical one, not merely some isomorphism between the two quotients.

## Depends on

- [Maps of rings with chosen ideals](maps-of-pairs.md)
- [The universal property defining henselization along an ideal](universal-map-of-pairs.md)
- [Ideal of a ring](../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)

## Proof depends on

- [Étale neighborhoods that preserve the quotient by the ideal](etale-neighborhoods.md)
- [The category of étale neighborhoods of the closed fibre is filtered](filtered-neighborhoods.md)
- [Constructing the henselization as a filtered colimit of rings](filtered-colimit-construction.md)
- [Quotient ring of a commutative ring by an ideal](../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md)
- [Ideal criterion for flatness of a module over a commutative ring](../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/flatness-ideal-criterion.md)
- [Étale morphisms of schemes](../../../AlgebraicGeometry/schemes-and-morphisms/etale-smooth-and-unramified-morphisms/etale-morphism-of-schemes.md)
- [Étale neighborhoods preserve quotients by powers of the ideal](etale-neighborhood-quotients-by-powers.md)
- [Quotients by compatible ideals in a filtered diagram](../../../Algebra/categories-of-algebraic-structures/rings-and-algebras/filtered-direct-limits-of-rings/quotients-by-compatible-ideals.md)

## Expansion

The stagewise lemma gives the canonical quotient isomorphism at each étale neighborhood. To apply the result on quotients by compatible ideals in a filtered diagram, verify that the ideals $I^nB$ are compatible under the transition maps, identify the ideal they induce in the colimit with $I^nA^h$, and check that the colimit of the stage isomorphisms is induced by $A\to A^h$.

## Related results

- [Sum, intersection and product of two ideals](https://github.com/facebookresearch/atlas-lean/blob/663630daf529d73a9d8a8100d07ef7235c8b87e4/graph/roadmap/RingTheory/commutative-rings/operations-on-ideals/sum-intersection-product-of-ideals.md)
- [Extension and contraction of ideals along a ring homomorphism](https://github.com/facebookresearch/atlas-lean/blob/21e84019b94bc2888ccce1566dab4c22ae0c9b00/graph/roadmap/RingTheory/commutative-rings/prime-ideals-and-radicals/extension-and-contraction-of-ideals.md)
- [Quotients by compatible ideals in a filtered diagram](https://github.com/facebookresearch/atlas-lean/blob/df367f3bcfa625d8eb72448e1959f9d3403c83e8/graph/roadmap/Algebra/categories-of-algebraic-structures/rings-and-algebras/filtered-direct-limits-of-rings/quotients-by-compatible-ideals.md)

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [More on Algebra, Lemma 15.12.2 and proof](https://stacks.math.columbia.edu/tag/0AGU).
- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Algebra, lifting a basis across a nilpotent ideal under the stated flatness obstruction](https://stacks.math.columbia.edu/tag/051H).
