# Weak preservation, replacement choices and accessibility

Let C be a cofibrantly generated model category, with fixed generating sets I and J and a common regular iteration length κ for which both small object arguments apply. Use the chosen functorial factorizations and their restrictions to initial and terminal arrows, giving replacement functors Q and R with natural trivial fibrations Q → Id and natural trivial cofibrations Id → R. Prove that Q and R preserve weak equivalences by naturality and two-out-of-three. Compare different choices by natural weak-equivalence spans or cospans and natural isomorphisms after localization. Under the additional combinatorial hypotheses below, prove accessibility at a common larger regular rank.

## Depends on

- [Cofibrant generation data](../../not-yet-classified/cofibrant-generation-data.md)
- [Cofibrant factorization data](../../not-yet-classified/cofibrantly-generated-factorization/cofibrant-factorization-data.md)
- [Fibrant factorization data](../../not-yet-classified/cofibrantly-generated-factorization/fibrant-factorization-data.md)

## Proof depends on

- [Cofibrant replacement from the generating cofibrations](../replacement-data-from-cofibrant-generation/from-generation.md) and [fibrant replacement from the generating trivial cofibrations](../replacement-data-from-cofibrant-generation/from-generation-2.md), for item 2.1
- [Cofibrant replacement preserves weak equivalences](../cofibrant-and-fibrant-replacement-data/q-map-weak.md) and [fibrant replacement preserves weak equivalences](../cofibrant-and-fibrant-replacement-data/r-map-weak.md), for item 2.2
- [Q comparison left weak](../weak-comparison-maps-between-replacement-functor/q-comparison-left-weak.md), [Q comparison right weak](../weak-comparison-maps-between-replacement-functor/q-comparison-right-weak.md) and [Q comparison counits](../weak-comparison-maps-between-replacement-functor/q-comparison-counits.md), for the span in item 2.3
- [R comparison left weak](../weak-comparison-maps-between-replacement-functor/r-comparison-left-weak.md), [R comparison right weak](../weak-comparison-maps-between-replacement-functor/r-comparison-right-weak.md) and [R comparison units](../weak-comparison-maps-between-replacement-functor/r-comparison-units.md), for the cospan in item 2.3

## Expansion

Retain the following mathematical requirements and their distinct source hypotheses.

- **2.1** Use both chosen functorial factorizations of arrows from the generating-source data and their replacement functors Q and R with natural trivial-fibration and trivial-cofibration maps. These are the replacements [from the generating cofibrations](../replacement-data-from-cofibrant-generation/from-generation.md) and [from the generating trivial cofibrations](../replacement-data-from-cofibrant-generation/from-generation-2.md).

- **2.2** State their object maps, morphism maps, factor equations and naturality. Preservation of weak equivalences from the replacement maps and two-out-of-three is on the pages for [Q](../cofibrant-and-fibrant-replacement-data/q-map-weak.md) and [R](../cofibrant-and-fibrant-replacement-data/r-map-weak.md).

- **2.3** The natural spans and cospans comparing two replacement choices, whose components are weak equivalences and which commute with the counits and units, are on the pages of the folder [Weak comparison maps between replacement functors](../weak-comparison-maps-between-replacement-functor/README.md). What remains is the induced natural isomorphisms after localization at the weak equivalences.

## Source-specific criteria

### Functorial factors from fixed generators

Fix generating cofibrations I and generating trivial cofibrations J for C, with domains small relative to the corresponding relative cell complexes. Choose a regular iteration length κ for which both small object arguments apply. The resulting factorizations define middle-object functors on the arrow category, their maps on commutative squares, and natural factor arrows satisfying the factorization equations. Keep these choices fixed. Their restrictions to initial and terminal arrows give Q and R with natural trivial fibrations QX to X and natural trivial cofibrations X to RX. Naturality and two-out-of-three give preservation of weak equivalences and the natural comparison zigzags between replacement choices.

### Accessibility in a combinatorial model category

Assume additionally that C is locally presentable, so that its cofibrantly generated model structure is combinatorial. Use the factorizations constructed by the small object argument with the fixed sets I and J. There is a common regular cardinal λ greater than κ such that C is locally λ-presentable, the generating domains and codomains are λ-presentable, the two middle-object functors and four factor-arrow functors are λ-accessible, and the full subcategory of weak equivalences in the arrow category is λ-accessible with a λ-accessible inclusion.

The accessibility rank does not change the fixed iteration length κ or its factorization maps. In the small object construction, maps out of the generating domains and codomains preserve sufficiently filtered colimits, finite limits of sets preserve these colimits, and the subsequent coproduct, pushout and transfinite colimit constructions commute with them. This is the stagewise argument in Rosický's Proposition 3.1; Remark 3.2 gives a common larger rank. Accessibility of the weak-arrow subcategory is the separate theorem in *On Combinatorial Model Categories*, Theorem 4.1.

### Related source criteria

- See [Enriched and monoidal left Bousfield localization](left-bousfield-localization.md#source-specific-criteria).
- See [Quillen presentation comparisons and coherence](presentation-comparisons.md#source-specific-criteria).
- See [Stable models for general T-spectra](stable-spectrum-models.md#source-specific-criteria).
- See [Replacement preserving algebraic structure](structured-replacements.md#source-specific-criteria).

## References

- Mark Hovey, [*Model Categories*](https://doi.org/10.1090/surv/063), Mathematical Surveys and Monographs 63, American Mathematical Society, 1999, Definition 2.1.17 and Theorem 2.1.14; the replacement construction after Proposition 1.1.8 and Definition 1.3.6. [Readable copy](https://doi.org/10.1090/surv/063).
- Jiří Rosický, [*Generalized Brown Representability in Homotopy Categories*](https://tac.mta.ca/tac/volumes/14/19/14-19.pdf#page=6), *Theory and Applications of Categories* 14, No. 19 (2005), 451–479, Proposition 3.1 and Remark 3.2, pages 456–457.
- Jiří Rosický, [*On Combinatorial Model Categories*](https://doi.org/10.1007/s10485-008-9171-2), *Applied Categorical Structures* 17 (2009), 303–316, Proposition 3.4 and its proof, the opening of Section 4, and Theorem 4.1. [Author's copy](https://www.math.muni.cz/~rosicky/papers/comb2.pdf).
