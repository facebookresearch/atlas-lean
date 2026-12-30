# Henselization of a ring along an ideal

The input is a ring and a chosen ideal, not necessarily a local ring and its maximal ideal. Henselization gives a universal map from that input to a Henselian pair. One constructs it using étale algebras that preserve the entire quotient ring. The resulting map is flat and preserves the quotients by the powers of the ideal (Stacks, Lemmas 15.12.1–2).

## The universal map and its neighborhoods

- [Maps of rings with chosen ideals](maps-of-pairs.md)
- [The universal property defining henselization along an ideal](universal-map-of-pairs.md)
- [Étale neighborhoods that preserve the quotient by the ideal](etale-neighborhoods.md)

## Realizing the universal map

- [The category of étale neighborhoods of the closed fibre is filtered](filtered-neighborhoods.md)
- [Idempotents are determined modulo an ideal in the Jacobson radical](idempotents-modulo-a-jacobson-ideal.md)
- [Lifting an idempotent of an integral algebra after an étale extension](lift-an-idempotent-after-etale-extension.md)
- [A special monic relation for a lift of a fibre projector](monic-relation-for-a-fibre-projector.md)
- [Étale lifting and the integral idempotent test](etale-sections-and-integral-idempotents.md)
- [The closed fibre after a map of pairs](closed-fibre-over-the-target-ideal.md)
- [The complementary factor of the diagonal has zero closed fibre](factor-off-the-diagonal.md)
- [Maps from a closed-fibre neighborhood to a Henselian target](unique-section-over-a-henselian-pair.md)
- [Constructing the henselization as a filtered colimit of rings](filtered-colimit-construction.md)

## Flatness at the stages and in the colimit

- [Étale ring maps and flatness](etale-ring-maps-and-flatness.md)
- [The finite relation criterion for flatness](finite-relation-criterion.md)
- [Stage representatives for filtered colimits of modules](filtered-colimit-of-modules.md)
- [Finite representatives and vanishing in filtered module colimits](finite-representatives-and-vanishing-in-filtered-module-colimits.md)
- [Flatness under small filtered colimits over a fixed base](flatness-under-small-filtered-colimits-over-a-fixed-base.md)

## The structure map

- [The ring map to the henselization of a pair is flat](flatness.md)
- [Henselization preserves the quotients by powers of the ideal](quotients-by-powers.md)

## Related results

- [A ring Henselian at an ideal](https://github.com/facebookresearch/atlas-lean/blob/fb6464d2d39b2d924774f3c55457d5d216f99d29/graph/roadmap/RingTheory/valuation-rings/henselian-pairs-and-change-of-ideal/henselian-at-an-ideal.md)
- [The Henselian pair condition depends only on the radical of the ideal](https://github.com/facebookresearch/atlas-lean/blob/fb6464d2d39b2d924774f3c55457d5d216f99d29/graph/roadmap/RingTheory/valuation-rings/henselian-pairs-and-change-of-ideal/changing-the-radical.md)
- [A Henselian pair ascends along an integral ring map](https://github.com/facebookresearch/atlas-lean/blob/fb6464d2d39b2d924774f3c55457d5d216f99d29/graph/roadmap/RingTheory/valuation-rings/henselian-pairs-and-change-of-ideal/integral-extension.md)
- [Henselian local ring](https://github.com/facebookresearch/atlas-lean/blob/7d261e516b10536593081f929b9b5e7c861cba2c/graph/roadmap/RingTheory/valuation-rings/henselian-local-ring-criteria/henselian-local-ring.md)
- [Étale algebra over a commutative ring](https://github.com/facebookresearch/atlas-lean/blob/5bb65a28233edf84873b13f38951b158a86fe5d6/graph/roadmap/RingTheory/algebras-and-differentials/etale-unramified-and-quasi-finite-algebras/etale-algebra.md)
- [The ring of stage representatives in a filtered colimit](https://github.com/facebookresearch/atlas-lean/blob/df367f3bcfa625d8eb72448e1959f9d3403c83e8/graph/roadmap/Algebra/categories-of-algebraic-structures/rings-and-algebras/filtered-direct-limits-of-rings/ring-of-stage-representatives.md)

The companion results on changing ideals concern whether a pair is Henselian. The construction here starts with an arbitrary pair instead.
- [The tensor product of two étale neighborhoods is a common refinement](tensor-product-common-refinement.md)
- [Parallel maps of étale neighborhoods have an étale coequalizer](etale-coequalizer-of-parallel-maps.md)
- [Étale neighborhoods preserve quotients by powers of the ideal](etale-neighborhood-quotients-by-powers.md)

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [More on Algebra, §15.12, Henselization of pairs](https://stacks.math.columbia.edu/tag/0EM7).
- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [More on Algebra, Lemma 15.12.1, including its proof](https://stacks.math.columbia.edu/tag/0A02).
- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [More on Algebra, Lemma 15.12.2 and proof](https://stacks.math.columbia.edu/tag/0AGU).
