# Closed symmetric monoidal stable structure

Under the source hypotheses below, the ordinary stable model of symmetric spectra has a closed symmetric monoidal smash product. Derive its smash product and internal Hom, retaining the replacement-unit axiom and the natural comparisons between replacement choices. Arbitrary-endpoint flatness has separate hypotheses and sources.

## Depends on

- [Stable models for general T-spectra](stable-spectrum-models.md)
- [Weak preservation, replacement choices and accessibility](functorial-replacements.md)
- [Diagram model structures and realization](diagram-models-realization.md)
- [Quillen equivalence](../quillen-equivalences-and-their-recognition/is-quillen-equivalence.md)
- [Monoidal closed category](../../../CategoryTheory/monoidal-categories/closed-monoidal-categories/monoidal-closed-category.md)

## Proof depends on

- [Naturality of currying in the first tensor factor](../../../CategoryTheory/monoidal-categories/closed-monoidal-categories/closed-monoidal-categories-and-internal-homs/currying-in-the-first-tensor-factor.md)
- [Naturality of currying in the second tensor factor](../../../CategoryTheory/monoidal-categories/closed-monoidal-categories/closed-monoidal-categories-and-internal-homs/currying-in-the-second-tensor-factor.md)
- [Naturality of currying in the target](../../../CategoryTheory/monoidal-categories/closed-monoidal-categories/closed-monoidal-categories-and-internal-homs/currying-in-the-target.md)

## Expansion

- **5.1** Stable pushout products, the replacement-unit axiom and the compatible action on spectra.
- **5.2** Derived smash and internal Hom; naturality of the tensor–Hom adjunction in the first factor, the second factor and the target; unit, associator, symmetry, coherence and comparisons between replacements.
- **5.3** Ordinary smash on two cofibrant factors; arbitrary-endpoint comparisons with a cofibrant or flat factor.
- **5.4** Exactness and homotopy-colimit comparisons under the stability and diagram-model hypotheses.

## Source-specific criteria

### Stable monoidality and the compatible model-category action

Let V be a left proper cellular closed symmetric monoidal model category. Let T be a cofibrant object of V, and assume that the domains of the chosen generating cofibrations of V are cofibrant. Then the ordinary stable model category SpΣ(V,T), whose objects are modules over the sphere symmetric sequence S(T), is a symmetric monoidal model category under smash over S(T). The pushout product of cofibrations is a cofibration and is a stable weak equivalence if either input is a stable weak equivalence. This is Hovey's stable monoidality theorem, Theorem 7.11 in the author's version 3, under that version's standing hypotheses of Sections 6–7.

If M is a left proper cellular V-model category and the domains of its chosen generating cofibrations are also cofibrant, the same theorem makes SpΣ(M,T) a model category enriched, tensored and cotensored over SpΣ(V,T). Hovey's Theorem 8.1 and Corollary 8.2 in that author's version concern transporting this structure back to an already T-stable base: they additionally require that tensoring with T be a Quillen equivalence on M.

Write 1 for the smash unit S(T), and choose a cofibrant replacement q: Q1 → 1. For every cofibrant spectrum X, both composites

\[
Q1\wedge X\xrightarrow{q\wedge1}1\wedge X\xrightarrow{\lambda_X}X,
\qquad
X\wedge Q1\xrightarrow{1\wedge q}X\wedge1\xrightarrow{\rho_X}X
\]

are stable weak equivalences. Hovey's proof of Theorem 7.3 in the author's version constructs a replacement of the spectrum unit from a replacement of the unit of V; the same witness works for the stable model because stable and level cofibrations agree. The unit axiom requires these comparison maps. It does not require the tensor unit itself to be cofibrant, and it must not be replaced by a claim that the positive unit is cofibrant.

### Derived closed symmetric monoidal structure

Let M be the resulting closed symmetric monoidal model category, with functorial cofibrant and fibrant replacements Q and R. The total derived constructions are represented by

\[
X\wedge^{\mathbb L}Y=QX\wedge QY,
\qquad
\mathbb R\operatorname{Hom}(X,Y)=\operatorname{Hom}(QX,RY).
\]

They give the closed symmetric monoidal structure on Ho(M), including the tensor–Hom adjunction natural in X, Y and Z, the unit represented by Q1, associativity, symmetry and their coherence equations. The unit comparison identifies Q1 with the image of 1 in Ho(M). Different functorial replacement choices yield the natural derived-functor comparisons. See Riehl, Definition 10.2.4, Example 10.2.5 and Theorem 10.2.6, which also refers to Hovey, *Model Categories*, Theorem 4.3.2.

For two cofibrant factors, ordinary smash represents derived smash. A weak-equivalence comparison with an arbitrary other endpoint uses the flatness results below; the pushout-product axiom alone gives preservation between cofibrant endpoints.

### Arbitrary-endpoint flatness in the classical sphere-spectrum models

In symmetric spectra of pointed simplicial sets, an S-cofibrant spectrum X satisfies: X∧− preserves all level weak equivalences and all stable weak equivalences, with no cofibrancy assumption on either endpoint of the weak-equivalence arrow. Every stable-cofibrant spectrum is S-cofibrant. These are Hovey–Shipley–Smith, Definition 5.3.6 and Corollary 5.3.10.

For the ordinary symmetric and orthogonal spectrum models over based compactly generated weak Hausdorff spaces, Mandell–May–Schwede–Shipley, Proposition 12.3, proves that smash with a cofibrant spectrum preserves stable weak equivalences at arbitrary endpoints. It also preserves π*-isomorphisms; in the orthogonal case these coincide with stable weak equivalences. Use the paper's specified diagram categories, ordinary q-cofibrations and based-space conventions. Its chosen index categories are nondegenerately based, and cofibrant objects have the corresponding nondegenerate-basepoint properties. No additional well-pointedness of the other arrow endpoints is stated in Proposition 12.3. A different topological model or a well-pointed subcategory requires its own preservation theorem.

Consequently, in these specified models an ordinary smash product with one cofibrant factor computes the derived smash product even when the other factor is arbitrary. The simplicial conclusion uses Hovey–Shipley–Smith, Corollary 5.3.10, and the topological conclusion uses Mandell–May–Schwede–Shipley, Proposition 12.3.

### Abstract symmetric spectra and positive symmetric flatness

Keep the abstract hypotheses separate from the classical and Hovey criteria. In Pavlov–Scholbach's spectral context, Definition 3.1.1, V is *nice* in the sense of Definition 2.3.1: pretty small, symmetric monoidal, h-monoidal, flat and tractable. The models on symmetric sequences are admissible under conditions (1)–(4) of Definition 2.3.3, and R is a commutative monoid in symmetric sequences. Proposition 3.4.2 proves flatness of both the ordinary stable and positive stable R-module models. Here flatness means that y□i is a weak equivalence for every weak-equivalence arrow y and cofibration i, including arbitrary endpoints of y. This gives the one-cofibrant-factor smash comparison in those models. This branch imposes no degreewise cofibrancy assumption on R.

For the cellular alternative in Section 9, retain the replacement hypotheses: V is symmetric monoidal, h-monoidal, flat, cellular, cofibrantly generated, quasitractable and strongly admissibly generated; the symmetric-sequence action models are projective; and every R_n is cofibrant for n≥0, including degree zero. Section 9 explains the corresponding extensions of the paper's results. Topological spaces belong to this alternative, rather than to the pretty-small combinatorial branch.

Proposition 3.5.1 gives symmetric flatness and symmetric h-monoidality for the **positive stable** R-module model, including the finite-family equivariant pushout-product and orbit conditions in the source's definitions. Those conditions are distinct from ordinary flatness. The further symmetroidality conclusion requires strong Y-admissibility as specified in that proposition. Retain the R-specific localizing maps of the source; an arbitrary commutative symmetric sequence is not silently replaced by a sphere S(T).

### Related source criteria

- See [Enriched and monoidal left Bousfield localization](left-bousfield-localization.md#source-specific-criteria).
- See [Quillen presentation comparisons and coherence](presentation-comparisons.md#source-specific-criteria).
- See [Positive models and rectification](positive-models-rectification.md#source-specific-criteria).
- See [Stable exactness and long exact sequences](stable-exactness.md#source-specific-criteria).

## References

- Mark Hovey, [*Spectra and symmetric spectra in general model categories*](https://doi.org/10.1016/S0022-4049(00)00172-9), *Journal of Pure and Applied Algebra* **165** (2001), 63–127; the fixed locators used above are Theorems 7.3, 7.11, 8.1 and Corollary 8.2 in [the author's version 3](https://arxiv.org/abs/math/0004051v3).
- Mark Hovey, [*Model Categories*](https://doi.org/10.1090/surv/063), Mathematical Surveys and Monographs **63**, American Mathematical Society, 1999, Definition 4.2.6 and Theorem 4.3.2.
- Emily Riehl, [*Categorical Homotopy Theory*](https://doi.org/10.1017/CBO9781107261457), New Mathematical Monographs **24**, Cambridge University Press, 2014, Definition 10.2.4, Example 10.2.5 and Theorem 10.2.6; [author's copy](https://emilyriehl.github.io/files/cathtpy.pdf).
- Mark Hovey, Brooke Shipley and Jeff Smith, [*Symmetric spectra*](https://doi.org/10.1090/S0894-0347-99-00320-3), *Journal of the American Mathematical Society* **13** (2000), 149–208, Definition 5.3.6 and Corollary 5.3.10; [published copy](https://homepages.math.uic.edu/~bshipley/symmetric.pdf).
- Michael A. Mandell, J. Peter May, Stefan Schwede and Brooke Shipley, [*Model categories of diagram spectra*](https://doi.org/10.1112/S0024611501012692), *Proceedings of the London Mathematical Society* **82** (2001), 441–512, Sections 1 and 6 and Proposition 12.3; [published copy](https://homepages.math.uic.edu/~bshipley/MMSS.pdf).
- Dmitri Pavlov and Jakob Scholbach, [*Symmetric operads in abstract symmetric spectra*](https://doi.org/10.1017/S1474748017000202), *Journal of the Institute of Mathematics of Jussieu* **18** (2019), 707–758, Definitions 2.3.1, 2.3.3 and 3.1.1, Propositions 3.4.2 and 3.5.1 and Section 9; [published reprint](https://jakobscholbach.github.io/reprints/Symmetric%20operads%20in%20abstract%20symmetric%20spectra.pdf).
