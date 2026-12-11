# Weakly étale ring maps

For a ring map $A\to B$, testing flatness of $B$ over $A$ and testing flatness of $B$ over $B\otimes_A B$ are different questions. Weak étaleness asks for both. The last two articles isolate what survives under base change or composition when one assumes only flatness of the multiplication maps.

## The two flatness conditions

- [The multiplication homomorphism from a tensor square](multiplying-the-tensor-factors.md)
- [Weak étaleness of a homomorphism of commutative rings](weakly-etale.md)
- [An étale ring map is weakly étale](etale-implies-weakly-etale.md)

## Weakly étale maps under base change and composition

- [Weak étaleness after arbitrary extension of scalars](weak-etaleness-after-base-change.md)
- [The composite of two weakly étale ring maps](weak-etaleness-in-a-tower.md)

## The multiplication condition on its own

- [Flatness of the multiplication map after base change](flat-multiplication-after-base-change.md)
- [Flatness of the multiplication map for a tower of rings](flat-multiplication-in-a-tower.md)

## Related articles

The absolute flatness of a ring is a property of all its modules, not the relative two-map condition. The étale and faithfully flat comparisons address different hypotheses:

- [Absolutely flat commutative ring](https://github.com/facebookresearch/atlas-lean/blob/68fa94c6e4b9d73563eaddc9a0f41ea6781609bb/graph/roadmap/RingTheory/commutative-rings/absolutely-flat-commutative-rings/definition.md)
- [Étale algebra over a commutative ring](https://github.com/facebookresearch/atlas-lean/blob/5bb65a28233edf84873b13f38951b158a86fe5d6/graph/roadmap/RingTheory/algebras-and-differentials/etale-unramified-and-quasi-finite-algebras/etale-algebra.md)
- [Étaleness is preserved by extension of scalars](https://github.com/facebookresearch/atlas-lean/blob/5bb65a28233edf84873b13f38951b158a86fe5d6/graph/roadmap/RingTheory/algebras-and-differentials/etale-unramified-and-quasi-finite-algebras/etaleness-after-base-change.md)
- [Module flatness descends along a faithfully flat ring map](https://github.com/facebookresearch/atlas-lean/blob/daf86fa32d38215cbf0b4c9e13e3a06bffb654d2/graph/roadmap/RingTheory/modules/flat-modules-and-exact-tensor-products/faithfully-flat-detection-and-descent/descending-module-flatness.md)

## Sources

- B. Bhatt and P. Scholze, [*The pro-étale topology for schemes*](https://arxiv.org/pdf/1309.1198v2), arXiv:1309.1198v2 (17 December 2014), Definition 2.3.1, p. 11, and Proposition 2.3.3, p. 12, for the relative flatness conditions and étale examples.
- O. Gabber and L. Ramero, [*Almost Ring Theory*](https://arxiv.org/pdf/math/0201175v3), arXiv:math/0201175v3 (22 July 2002), Example 2.1.2(ii), p. 7, and Definition 3.1.1(iii)–(iv) and Lemma 3.1.2(i)–(ii), p. 39, for base change and composition of each condition in the ordinary-ring case.
