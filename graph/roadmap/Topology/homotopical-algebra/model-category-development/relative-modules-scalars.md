# Relative tensor, Hom and change of scalars

For admissible algebra objects, develop left modules, right modules and bimodules, derived relative tensor and internal Hom. Prove the derived tensor-Hom adjunction, associativity and units, and identify bar constructions computing relative tensor under their cofibrancy conditions. Algebra maps give extension/restriction-of-scalars Quillen adjunctions and coherent derived composition. Weak equivalences of algebras yield module equivalences only with the required cofibrancy or flatness hypotheses.

## Depends on

- [Closed symmetric monoidal stable structure](stable-monoidal-structure.md)
- [Transfer to operadic algebras and modules](algebra-module-transfer.md)
- [Replacement preserving algebraic structure](structured-replacements.md)
- [Quillen equivalence](../quillen-equivalences-and-their-recognition/is-quillen-equivalence.md)

## Expansion

Retain the following mathematical requirements and their distinct source hypotheses.

- **11.1** Provide left modules, right modules, and bimodules over admissible algebra objects, including derived relative tensor and internal Hom.

- **11.2** expose the derived tensor–Hom adjunction, associativity and unit comparisons, functoriality, and bar constructions computing relative tensor under stated hypotheses.

- **11.3** For an algebra map, provide extension/restriction-of-scalars Quillen adjunctions and derived composition laws.

- **11.4** Prove invariance under weak equivalence of algebras with the required cofibrancy/flatness assumptions.

## Source-specific criteria

### All module orientations and their transferred models

Let C be a complete and cocomplete closed symmetric monoidal model category with specified generating cofibrations I and generating trivial cofibrations J. Retain the required source smallness of their actual free images and the acyclic tensor-cell condition used for transfer.

The monoid axiom and those smallness conditions give the created model on left modules over any associative unital monoid A. Apply the same result to the opposite monoid for right modules, and to A tensor B-opposite for (A,B)-bimodules. Weak equivalences and fibrations are the underlying ones. This existence route does not require the underlying algebra objects or their unit maps to be cofibrant.

For a fixed underlying-cofibrant scalar, the pushout-product axiom gives an alternative acyclic tensor-cell input without the full global monoid axiom. Smallness must still be proved. Schwede–Shipley Remark 2.4 permits this direct source-smallness verification; it does not require a topological category to be locally presentable.

For a commutative A, the free-generator argument also gives the balanced module pushout-product law. To obtain the modern monoidal-model structure and its derived units, retain the replacement-unit condition separately; it is automatic when the relative unit is cofibrant.

### Relative tensor as a Quillen bifunctor

Use the actual transferred models on (A,B)-, (B,D)- and (A,D)-bimodules, with their original free generating cells and balanced tensor/Hom adjunctions. Tensor preserves the required coequalizers, and the two Hom constructions preserve the corresponding equalizers.

A sufficient generator route requires the middle algebra B to be cofibrant as an object of C. Indeed, the tensor pushout-product of free (A,B) and (B,D) generators is the free (A,D) image of the base pushout-product of i with B tensor j, after the original associators. The functor B tensor (-) preserves cofibrations and trivial cofibrations. The base pushout-product law and Hovey's generator test therefore give the full relative Quillen bifunctor. The outer scalars A and D need the transferred model/source conditions; their underlying cofibrancy is not used in this generator argument.

This is the general bimodule application of Hovey Lemma 4.2.4 and Corollary 4.2.5. Schwede–Shipley Theorem 4.1(2) and its proof give the commutative module case, where a free scalar factor cancels. That commutative result alone is not a statement about arbitrary associative bimodule composition. A different spectral route must earn its actual tensor criterion in place of the sufficient middle-scalar cofibrancy assumption.

Hovey Proposition 4.3.1 then gives the complete derived adjunction of two variables, with tensor evaluated on both cofibrant replacements and Hom evaluated on a cofibrant source and fibrant target. Retain all parameter and target naturality maps.

### Derived associativity and regular units

For three composable bimodules, prove the two middle-scalar tensor criteria. The two intermediate tensor objects are cofibrant, so their actual Q counits give weak tensor comparisons. The original associator between the un-replaced intermediate tensors then induces the derived associator. This is the Q-counit construction in the proof of Hovey Theorem 4.3.2, applied to the distinct bimodule categories. The source and intermediate replacement choices remain part of the comparisons.

The regular (A,A)-bimodule A is the ordinary relative unit. It need not be cofibrant over A tensor A-opposite. For the derived unit, use the actual replacement Q(A) -> A and prove both of its tensor whiskerings weak on cofibrant bimodules before composing with the original unitors. Hovey Definition 4.2.6 states these two replacement-unit conditions, and Theorem 4.3.2 explains the resulting unit maps. A cofibrant ambient unit together with underlying cofibrancy of A is one sufficient route through the one-sided modules. The actual free-generator and colimit/retract calculation must show that forgetting a cofibrant bimodule to either one-sided module preserves cofibrancy; the regular one-sided module is free on the cofibrant ambient unit. The one-sided tensor Quillen law then applies to the actual forgotten Q(A) -> A map between cofibrant one-sided endpoints. This proves the replacement-unit maps without requiring A to be a cofibrant diagonal bimodule. Otherwise an actual flatness/replacement-unit producer is required.

The resulting category of (A,A)-bimodules is monoidal under relative tensor, with no claimed symmetry for a noncommutative A. Over a commutative scalar, the corresponding module category can be closed symmetric monoidal under its separate unit and tensor inputs. EKMM III.3.4–3.6 and III.6.1–6.4 give the ordinary bimodule associativity, regular units, free reductions and tensor/Hom maps.

For scalar extension functors, coherent derived composition is covered by Shulman's published NYJM Theorem 3.2. Theorem 7.6 and Corollary 7.7 retain the derived adjunction and mate structure. This concerns the actual left/right Quillen scalar functors; the relative tensor remains a Quillen bifunctor and uses its own two-variable derivation. The published enriched bar deformation theorem below supplies a separate route to derived weighted tensor products under its full replacement hypotheses.

### Actual two-sided bar realization

In the general simplicial monoidal-model route, require a well-pointed algebra A: its underlying object is cofibrant and its unit inclusion is a cofibration. Use cofibrant right and left modules whose underlying objects are cofibrant, and the actual compatible simplicial realization.

The full simplicial bar has terms M tensor A^(tensor q) tensor N, with the original action, multiplication and unit maps. Riehl Definition 9.1.1 gives the enriched simplicial bar and Definition 9.1.5 its realization. For the model-category sufficient route, Lemma 9.2.4 requires a monoidal model category V with a strong monoidal Quillen adjunction from simplicial sets, a V-model category, cofibrant hom-objects of the enriched indexing category, and cofibration unit maps. Its proof identifies the Reedy-cofibrant bar source and its homotopical realization. In the one-object algebra case, the hom-object and unit requirements are exactly those on A. Keep the degree-zero latching condition as well as the iterated unit pushout-product conditions in the positive degrees.

Retain all of Riehl Assumptions 9.2.5: in particular, there must be actual functorial deformations into pointwise cofibrant enriched diagrams and weights. Ordinary objectwise replacement cannot simply be assumed to preserve enriched actions. Theorem 9.2.6 and Corollary 9.2.7 then prove that the corrected two-sided bar computes the derived weighted tensor product. Remark 9.2.8 permits omission of the extra correction for already pointwise-cofibrant inputs. Theorem 14.3.1 gives the Reedy weighted tensor Quillen theorem used for realization. These are stated hypotheses of this route, rather than automatic consequences of arbitrary scalar model existence.

Prove the augmentation using the actual extra-degeneracy contraction and tensor/realization compatibility. It is not a pointwise weak-equivalence assumption on the simplicial augmentation. Keep the full bimodule actions and naturality of the resulting comparison.

The EKMM route has different sufficient hypotheses. III.3.8 proves that a cell right R-module is relatively flat against every weak left-module map. IV.7.5 therefore proves the actual bar augmentation weak for a cell right module and any left module. IV.7.6 separately gives properness when R is a q-cofibrant S-algebra. Example XII.1.2 is the underlying simplicial section and homotopy used for the contraction; X.1.2–1.5 give its realization and module-action compatibility. These facts do not assert diagonal regular-bimodule cofibrancy or cofibrancy of the S-module unit.

### Extension of scalars and its derived composition

For an associative algebra map f:A->B, use the actual balanced extension/restriction adjunction and the created module models. Restriction preserves the underlying maps, so it preserves fibrations and trivial fibrations. Extension is left Quillen without a weak-map or underlying scalar-cofibrancy hypothesis. The same created-class argument applies to either scalar of a bimodule.

Retain the full derived units and counits. For A->B->D, the ordinary associator and relative unit give the extension composition isomorphism; equivalently it is the mate of the full restriction composition isomorphism. Derive those actual maps using the chosen replacements. Identity, composition and associativity comparisons must satisfy their full natural coherence laws; Shulman NYJM Theorems 3.2 and 7.6 give the coherent derivation of the actual Quillen functors and their mates. EKMM III.4.1 gives the associative scalar adjunction and its derived adjunction; III.3.4–3.5 give the ordinary associativity and units from which scalar composition is formed.

### Relative flatness and weak-algebra invariance

Let f:A->B be a weak equivalence of associative algebras. For every cofibrant left A-module N, require that (- tensor_A N) carry every underlying weak equivalence of right A-modules to a weak equivalence. This is the relative flatness hypothesis of Schwede–Shipley Theorem 4.3. It makes the actual unit N -> B tensor_A N weak and proves the extension/restriction Quillen equivalence. The theorem does not assume that B is underlying cofibrant.

A conventional producer must earn that relative flatness from its free-module cell induction, coefficient flatness and the required weak-equivalence closure. A concrete spectral producer must use its own chosen weak class and source histories. EKMM III.3.8 and III.4.2 supply the cell-module route, including arbitrary S-algebras.

For a weak scalar change in a bimodule category, apply the relative-flatness criterion to the appropriate enveloping scalar, or earn the full corresponding bimodule free-cell comparison criterion. Retain flatness of the independent coefficient as well as flatness of the generating coefficients and the required cell-comparison closure. Underlying cofibrancy of the independent coefficient is a sufficient way to earn its factor when cofibrant ambient objects are flat; it does not replace the other source or cell inputs. Existence of the two bimodule models alone does not prove the full flatness criterion. The resulting invariance comparisons retain the actual units and respect the derived scalar composition laws.

### Related source criteria

- See [Diagram model structures and realization](diagram-models-realization.md#source-specific-criteria).
- See [Replacement preserving algebraic structure](structured-replacements.md#source-specific-criteria).

## References

The Schwede–Shipley numbering below is that of the published 2000 article. The 1998 v1 preprint numbers the module and weak-scalar results 3.1 and 3.3 instead.

- Schwede–Shipley, *Algebras and modules in monoidal model categories*, *Proc. London Math. Soc.* 80 (2000), 491–511: Theorem 4.1(1)–(2), Remark 4.2 and Theorem 4.3, printed pp.499–500 / PDF pp.9–10; direct source smallness in Remark 2.4, printed p.496 / PDF p.6; module generator proof, printed pp.505–506 / PDF pp.15–16. [Author PDF](https://homepages.math.uic.edu/~bshipley/monoidal.pdf#page=9); [1998 v1 preprint](https://arxiv.org/pdf/math/9801082v1).
- Hovey, *Model Categories* (1999), Definition 4.2.1, Lemma 4.2.4 and Corollary 4.2.5, printed pp.107–109 / PDF pp.117–119; Proposition 4.3.1 and Theorem 4.3.2 with proof, printed pp.115–117 / PDF pp.125–127. [AMS edition](https://doi.org/10.1090/surv/063).
- Riehl, *Categorical Homotopy Theory*, Cambridge University Press, New Mathematical Monographs 24 (2014): Definitions 9.1.1 and 9.1.5, printed pp.109–111 / PDF pp.125–127; Lemma 9.2.4, printed pp.112–113 / PDF pp.128–129; Assumptions 9.2.5, Theorem 9.2.6, Corollary 9.2.7 and Remark 9.2.8, printed pp.113–114 / PDF pp.129–130; Theorem 14.3.1, printed pp.194–195 / PDF pp.210–211. [Author PDF](https://emilyriehl.github.io/files/cathtpy.pdf#page=128); [publication and author-copy information](https://emilyriehl.github.io/books/).
- Shulman, *Comparing composites of left and right derived functors*, *New York Journal of Mathematics* 17 (2011), 75–125: Theorem 3.2, printed p.83 / PDF p.9; Theorem 7.6, printed p.98 / PDF p.24; Corollary 7.7, printed p.99 / PDF p.25. [Journal PDF](https://nyjm.albany.edu/j/2011/17-5p.pdf#page=9).
- Elmendorf–Kriz–Mandell–May, *Rings, Modules, and Algebras in Stable Homotopy Theory* (1997), III.3.1–3.8, printed pp.58–60 / author PDF pp.71–73; III.6.1–6.8, printed pp.65–67 / PDF pp.78–80. [Author PDF](https://www.math.uchicago.edu/~may/BOOKS/EKMM.pdf#page=72).
- EKMM, III.4.1–4.2, printed pp.61–62 / author PDF pp.74–75: ordinary and derived scalar adjunction, and weak-scalar invariance. [Author PDF](https://www.math.uchicago.edu/~may/BOOKS/EKMM.pdf#page=74).
- EKMM, IV.7.2 and IV.7.5–7.6, printed pp.88–89 / author PDF pp.101–102: the actual two-sided bar, its weak augmentation and separate properness criterion. [Author PDF](https://www.math.uchicago.edu/~may/BOOKS/EKMM.pdf#page=101).
- EKMM, Example XII.1.2, printed p.210 / author PDF p.223, together with X.1.2–1.5, printed pp.180–182 / PDF pp.193–195: underlying contraction and realization. [Author PDF](https://www.math.uchicago.edu/~may/BOOKS/EKMM.pdf#page=223).
