# Stable models for general T-spectra

Let C be a closed symmetric monoidal model category and T a cofibrant stabilizing object. Develop sequential and symmetric T-spectra, their evaluation/free adjunctions and projective level structures, and the stable structures supplied by the cellular or combinatorial existence hypotheses of the chosen source. Symmetric spectra use the commutative sphere Day monoid S(T) and its module presentation. The stable fibrant objects are level-fibrant spectra whose adjoint structure maps are weak equivalences. The existence hypotheses and the tensor compatibility of T are part of each theorem.

## Depends on

- [Weak preservation, replacement choices and accessibility](functorial-replacements.md)
- [Diagram model structures and realization](diagram-models-realization.md)
- [Enriched and monoidal left Bousfield localization](left-bousfield-localization.md)
- [Quillen equivalence](../quillen-equivalences-and-their-recognition/is-quillen-equivalence.md)
- [Simplicial set](../../simplicial-homotopy-theory/simplicial-set.md)
- [Cellular generating families](stable-spectrum-model-prerequisites/cellular-generators.md)
- [Sequential spectra for a Quillen endofunctor](stable-spectrum-model-prerequisites/sequential-spectra/spectra.md)
- [Free sequential spectra and evaluation](stable-spectrum-model-prerequisites/sequential-spectra/free-evaluation.md)
- [The commutative sphere monoid of a coordinate](stable-spectrum-model-prerequisites/symmetric-spectra/sphere-monoid.md)
- [Symmetric spectra as sphere modules](stable-spectrum-model-prerequisites/symmetric-spectra/sphere-modules.md)
- [Free symmetric spectra and evaluation](stable-spectrum-model-prerequisites/symmetric-spectra/free-evaluation.md)
- [Sequential stabilization maps](stable-spectrum-model-prerequisites/sequential-spectra/stabilization-maps.md)
- [Symmetric stabilization maps](stable-spectrum-model-prerequisites/symmetric-spectra/stabilization-maps.md)
- [Untwisted prolongation of the coordinate](stable-spectrum-model-prerequisites/sequential-spectra/prolongation.md)
- [Shift adjunction on sequential spectra](stable-spectrum-model-prerequisites/sequential-spectra/shifts.md)
- [The tensor action on symmetric spectra](stable-spectrum-model-prerequisites/symmetric-spectra/tensor-action.md)
- [Shift adjunction on symmetric spectra](stable-spectrum-model-prerequisites/symmetric-spectra/shifts.md)
- [Free sphere spectra of based spaces](stable-spectrum-model-prerequisites/free-sphere-spectra.md)
- [The successor map for sphere spectra](stable-spectrum-model-prerequisites/sphere-successor.md)

## Proof depends on

- [Compactness of the free generating endpoints](stable-spectrum-model-prerequisites/free-compactness.md)
- [Projective model structure on sequential spectra](stable-spectrum-model-prerequisites/sequential-spectra/projective-model.md)
- [Cellularity of the sequential projective model](stable-spectrum-model-prerequisites/sequential-spectra/projective-cellularity.md)
- [Projective model structure on symmetric spectra](stable-spectrum-model-prerequisites/symmetric-spectra/projective-model.md)
- [The sequential free adjunction is Quillen](stable-spectrum-model-prerequisites/sequential-spectra/projective-free-adjunction.md)
- [The symmetric free adjunction is Quillen](stable-spectrum-model-prerequisites/symmetric-spectra/projective-free-adjunction.md)
- [Stable model structure on sequential spectra](stable-spectrum-model-prerequisites/sequential-spectra/stable-model.md)
- [Stable model structure on symmetric spectra](stable-spectrum-model-prerequisites/symmetric-spectra/stable-model.md)
- [Fibrant sequential spectra](stable-spectrum-model-prerequisites/sequential-spectra/fibrant-spectra.md)
- [Fibrant symmetric spectra](stable-spectrum-model-prerequisites/symmetric-spectra/fibrant-spectra.md)
- [Inverting the sequential coordinate](stable-spectrum-model-prerequisites/sequential-spectra/coordinate-inversion.md)
- [Inverting the symmetric coordinate](stable-spectrum-model-prerequisites/symmetric-spectra/coordinate-inversion.md)
- [Precomposition by the sphere successor map](stable-spectrum-model-prerequisites/successor-transpose.md)
- [The free sphere comparison with degree zero](stable-spectrum-model-prerequisites/sphere-composite.md)

## Expansion

The [prerequisite chapters](stable-spectrum-model-prerequisites/README.md) separate the two cellular constructions. For **1.1–1.3**, also give the full reconstruction and ordinary–enriched comparison below. For **1.4–1.6**, keep the prescribed generators and factorizations, distinguish the weaker level hypotheses from the cellular case, and treat ordinary suspension and the two-index sphere-power tests separately.

Retain the following mathematical requirements and their distinct source hypotheses.

- **1.1** Provide usable sequential and symmetric `T`-spectrum models, with constructors from compatible level data, structure maps, symmetric actions, and morphisms.

- **1.2** Include evaluation/free adjunctions and extensionality for morphisms.

- **1.3** For symmetric T-spectra, construct and use the commutative sphere Day monoid `S(T)` and its module presentation.

- **1.4** construct the actual stable model structures under explicit hypotheses; identify cofibrations, weak equivalences, and fibrations.

- **1.5** Characterize fibrant objects as level-fibrant spectra with weak-equivalence adjoint structure maps.

- **1.6** Include comparison with the level model and the stabilization adjunction.

## Source-specific criteria

### The complete commutative sphere Day monoid

Let V be closed symmetric monoidal with the small coproducts and coequalizers needed for the finite-bijection Day convolution, and let T be an object. Construct the actual symmetric sequence with degree n the ordered tensor power T tensor ... tensor T and with the complete symmetric-group action induced by V's braiding. Its degree-zero object is the actual tensor unit. The original power associators and block permutations give the lax symmetric monoidal structure and hence a commutative Day monoid S(T), with every unit, product, action and naturality law. Supply the monoid on the specified symmetric-sequence carrier and retain all chosen Day/coend comparison maps. Cofibrancy of T is used in model results, not in these algebraic monoid laws.

### The full sphere-module presentation equivalence

Under the actual S(T) Day monoid constructed above, identify the specified symmetric-spectrum carrier with the original sequence presentation: full finite-index actions, all bonding maps, every tensor-power coefficient and all spectrum morphisms. Construct both object and morphism functors, original inverse natural isomorphisms, both complete unit/counit maps and all reconstruction equations. Identify the free/evaluation adjunctions on this same carrier. Keep both the actual ordinary Day and genuine enriched presentations and prove their comparison from their universal properties; a supplied monoid or bare sequence does not supply this equivalence.

### Level models from original free generators

Let V be a pointed cofibrantly generated closed symmetric monoidal model category and T a cofibrant object. Fix its actual generating cofibrations and trivial cofibrations at a common regular small-object cardinal, with small sources and the actual chosen ordinal bottom. Require the conventional cellular source-Hom preservation hypotheses on the original free-cell chains. Construct projective level models on the original sequential and symmetric T-spectrum carriers: weak equivalences and fibrations are levelwise, and cofibrations and trivial cofibrations are generated by the actual free images. Derive the evaluated generator classes from tensor powers of T, unitors in degree zero and finite copowers; the tensor unit need not be declared cofibrant for that degree-zero calculation. Retain all five classes and actual functorial factors, and make every free/evaluation adjunction Quillen.

### Stable model existence from cellular hypotheses

Let V be a pointed left proper cellular closed symmetric monoidal model category and T cofibrant. Use the original projective sequential and symmetric T-spectrum level models, their actual free/evaluation adjunctions and generating domains/codomains. Construct stable models by localization at the actual free maps F(n+1)(T tensor QA) to F(n)(QA), for every generating domain or codomain A and its original cofibrant approximation QA; retain the symmetric block actions. Prove the existence hypotheses for this localization from these conventional cellular inputs. Cofibrations are unchanged, weak equivalences are the derived local maps, and fibrant objects are level-fibrant spectra whose original adjoint bonding maps to internal Hom(T,-) are weak equivalences. Identify the level-to-stable Quillen adjunction, free stabilization maps and full original factorization/replacement data. The stated hypotheses imply the localized model structure and its model-category axioms.

### Coordinate inversion and degree shifts

For stable sequential spectra, the untwisted prolongation of the specified left Quillen coordinate G and the degree-raising left shift are Quillen equivalences. For stable symmetric T-spectra, use the tensor action by T and the symmetric degree-raising left shift. In each case the derived coordinate functor identifies naturally with the derived right shift, and the derived left shift with the derived right coordinate functor. These identifications give the inverse comparisons in the homotopy category. [Hovey, Theorems 3.9 and 8.10 and their proofs](https://doi.org/10.1016/S0022-4049(00)00172-9)

### The ordinary suspension criterion

In a pointed model category the ordinary derived suspension is the tensor with the simplicial circle in the canonical action of the homotopy category of pointed simplicial sets. Its right adjoint is the derived loop functor. To deduce ordinary stability from coordinate inversion, use a specified weak comparison of T with a cofibrant representative of the ordinary suspension of the coefficient tensor unit. Use the derived action to carry that comparison to the spectra, and identify the action by the suspended unit with ordinary suspension, naturally in the spectrum. The resulting natural isomorphism with the derived coordinate equivalence makes ordinary suspension and its right adjoint inverse equivalences. Hovey's compatibility of the homotopy simplicial action with the derived monoidal action applies to monoidal pointed simplicial model categories in Corollary 5.7.7. [Hovey, Corollary 5.7.7 and Definitions 6.1.1 and 7.1.1](https://doi.org/10.1090/surv/063)

For symmetric spectra of pointed simplicial sets at T = S¹, the tensor comparison is the natural isomorphism between X smash F_0(K) and the prolongation of X smash K, for every pointed simplicial set K. The free spectrum F_0(S⁰) is the sphere unit. Taking K = S¹ identifies the derived coordinate action with ordinary suspension, and the symmetric coordinate Quillen equivalence gives ordinary stability. [Hovey–Shipley–Smith, Section 2.2, p. 163, and Theorem 3.1.14](https://doi.org/10.1090/S0894-0347-99-00320-3) [Hovey, Theorems 8.10–8.11](https://doi.org/10.1016/S0022-4049(00)00172-9)

### Left properness of the level models

Let V be a pointed left proper closed symmetric monoidal model category and T cofibrant. Retain the actual generating I and J families, common regular small-object cardinal, original ordinal bottom, and source-Hom hypotheses of the constructed sequential and symmetric T-spectrum projective level models. Prove that a pushout of any original level weak equivalence along any original level cofibration is again a level weak equivalence, on both canonical and original spectrum carriers. The factor choices and five level classes remain the constructed ones. This proof uses generator tensor membership in every degree, including the original degree-zero unitors; no cofibrancy of the tensor unit is assumed.

### Cellularity of the original free level generators

Let V be a pointed left proper cellular closed symmetric monoidal model category and T cofibrant. Retain the original cellular generating families, their compact/small domains and codomains, and the actual common-rank source-Hom conditions used by the constructed T-spectrum level models. Prove the cellular source conditions for those same sequential and symmetric level models: the actual free generating sources satisfy the required compactness and smallness on their original cell chains, the original cofibrations satisfy the cellular effective-monomorphism condition, and the models are left proper. Preserve the original free/evaluation maps, ordinal shapes and colimit cocones. These properties give cellularity of the projective level models.

### The original free stabilization/Omega dictionary

Let V and T satisfy the original pointed left proper cellular T-spectrum source hypotheses, with the constructed projective level models and their actual free/evaluation adjunctions. For every original generating domain or codomain A and its original cofibrant approximation QA, construct the small family of actual maps F(n+1)(T tensor QA) to F(n)(QA), retaining all symmetric block actions. Prove that an original level-fibrant spectrum is local for this same family exactly when each original adjoint bonding map to internal Hom(T,-) is a base weak equivalence. Retain all original degrees, generator endpoints, replacements and mapping comparisons. The localization existence theorem and this equivalence characterize the stable model and its fibrant objects.

### All higher native stabilization families

Construct the native one-step and higher stabilization families for sequential, symmetric and orthogonal sphere spectra. Retain every degree pair (n,a), the full ordered sphere-power coefficient, both free endpoints and the inverse enriched-Hom transpose. The power-one formula uses the actual coefficient unitor. Prove the equivalence of higher-family locality and the Omega condition from the original successor recognition and higher-power weak transposes. In the symmetric case retain every block-permutation inclusion; in the orthogonal case retain the representation sphere and continuous inclusion at every dimension pair.

### Zero and higher stabilization equations without new endpoint restrictions

State all zero-degree and higher-degree stabilization equations on the original families: the zero coefficient and transpose, power-one successor/unitor equation, both directions of higher Omega recognition, and the corresponding weak tests. Preserve both free endpoints, every symmetric and orthogonal inclusion label, and the one-step versus higher-family local-fibrancy comparison. Do not add endpoint-cofibrancy assumptions to an arbitrary-endpoint recognition statement.

### Sphere-power closed transposes and higher Omega tests

Construct the complete closed-currying comparison for each ordered sphere power, identify its higher adjoint structure map and prove the higher weak test by the original successor and Brown arguments. Prove that the full higher-family Omega tests are equivalent to the original one-step condition. Keep the actual coefficient insertion and unitor maps in every degree.

### Related source criteria

- See [Enriched and monoidal left Bousfield localization](left-bousfield-localization.md#source-specific-criteria).
- See [Quillen presentation comparisons and coherence](presentation-comparisons.md#source-specific-criteria).

## References

- Mark Hovey, [*Spectra and symmetric spectra in general model categories*](https://arxiv.org/abs/math/0004051v3).
- Mark Hovey, [*Model Categories*](https://doi.org/10.1090/surv/063), AMS, 1999, Corollary 5.7.7 and Definitions 6.1.1 and 7.1.1. [Readable text](https://doi.org/10.1090/surv/063)
- Mark Hovey, Brooke Shipley and Jeff Smith, [*Symmetric spectra*](https://doi.org/10.1090/S0894-0347-99-00320-3), *Journal of the American Mathematical Society* 13 (2000), 149–208. [Readable published text](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/symm2.pdf)
- Philip S. Hirschhorn, *Model Categories and Their Localizations*, AMS, 2003, with the author’s 2018-08-01 errata.
- Mandell, May, Schwede and Shipley, [*Model categories of diagram spectra*](https://www.math.uchicago.edu/~may/PAPERS/mmssLMSDec30.pdf), Sections 10 and 12.
