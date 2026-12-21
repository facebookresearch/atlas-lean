# Structured algebra under monoidal Quillen comparison

Lift monoidal Quillen adjunctions to operadic algebras and modules, retaining the specified operad maps, algebra actions and adjunctions. Separate the actual left adjoints from application of the underlying left functor to coefficients. Compare the underlying derived functors for each stated lift. The strict commutative case has additional hypotheses and, in the weak monoidal route, a zigzag of Quillen equivalences.

## Depends on

- [Quillen presentation comparisons and coherence](presentation-comparisons.md)
- [Transfer to operadic algebras and modules](algebra-module-transfer.md)
- [A concrete E-infinity operad and algebra model](concrete-e-infinity.md)
- [Replacement preserving algebraic structure](structured-replacements.md)
- [Positive models and rectification](positive-models-rectification.md)
- [Relative tensor, Hom and change of scalars](relative-modules-scalars.md)
- [Quillen equivalences](../quillen-equivalences-and-their-recognition/is-quillen-equivalence.md)
- [Adjunction between functors](../../../CategoryTheory/adjunctions-and-kan-extensions/adjunction.md)
- [Lax monoidal structures on functors](../../../CategoryTheory/monoidal-categories/monoidal-functors-and-transport/lax-monoidal-structures-on-functors/statement.md)
- [The oplax monoidal structure on a left adjoint](../../../CategoryTheory/monoidal-categories/monoidal-functors-and-transport/lax-monoidal-structures-on-functors/oplax-monoidal-structure-on-a-left-adjoint.md): the unit and tensor comparisons in the weak monoidal hypotheses.
- [Quillen adjunctions](../quillen-adjunctions-and-quillen-functors/is-quillen-adjunction.md)

## Proof depends on

- [Quillen adjunctions through the right adjoint](../quillen-adjunctions-and-quillen-functors/is-quillen-adjunction-iff.md): the criterion for full model categories.

## Expansion

- **12.1** The specified operad, algebra, monoid and module adjunctions, their units and counits, and the underlying comparison maps.
- **12.2** Symmetry of the induced oplax structure and the weak equivalence conditions on the tensor and unit comparisons. Lifted Quillen equivalences for full models and, separately, for the projectively $\Sigma$-cofibrant semi-model case.
- **12.3** Underlying derived comparisons and weak scalar invariance under the stated unit, flatness and cell-retract conditions. Derived identity and composition laws for the lifted functors and point-set comparison squares for scalar extension and base change.
- Strict commutative transport: the strong monoidal lift and the weak monoidal rectification zigzag.

## Source-specific criteria

### The specified operadic lift

Let C and D be locally presentable closed symmetric monoidal categories, with tensor preserving colimits in each variable. Let F:C ⇄ D:G be an adjunction with G symmetric lax monoidal. Fix a set W of colors, a W-colored operad O in C, a W-colored operad P in D, and an operad map f:O → G(P).

Applying G to a P-algebra and restricting its action along f defines a functor G_f:Alg_P(D) → Alg_O(C). Its action uses the finite tensor comparisons of G, including the nullary comparison. Adjoint lifting gives a left adjoint F_f. The right underlying square commutes, and the images of free algebras satisfy the natural free-functor comparison. The underlying left comparison χ_A:F(U A) → U(F_f A) is the coefficientwise adjunct of the structured unit A → G_f(F_f A).

If both algebra categories have full transferred models with weak equivalences and fibrations created by their colorwise forgetful functors, and F ⊣ G is Quillen, then F_f ⊣ G_f is Quillen. This is the lift of White–Yau, Definition 3.3.4 and equations (3.3.5)–(3.3.8); see also the proof of Pavlov–Scholbach, Theorem 8.10.

For forward operad transport, use the operad left adjoint F_Oper to the coefficientwise lax operad functor G, and take f to be its unit O → G(F_Oper O). F_Oper and F_f are the constructed left adjoints. Application of a merely weak monoidal F to the underlying collection does not itself supply operad transport.

### Weak monoidal operadic Quillen equivalence

Use the symmetric oplax structure on F induced by the given lax structure on G. Require its map F(X ⊗ Y) → F(X) ⊗ F(Y) to be a weak equivalence whenever X and Y are cofibrant. Choose a cofibrant replacement q:Q1_C → 1_C and require the composite

F(Q1_C) → F(1_C) → 1_D

of F(q) with the induced oplax unit map, the adjunct of 1_C → G(1_D), to be a weak equivalence. An underlying Quillen equivalence is required for the equivalence conclusions. These are Pavlov–Scholbach, Definition 8.1, and White–Yau, Definition 2.3.6.

Assume C and D are cofibrantly generated closed symmetric monoidal model categories whose cofibrations and trivial cofibrations are generated, under weak saturation, by maps with cofibrant sources. This is the tractability condition used in the published Pavlov–Scholbach paper, §2, p.564. The convention that “tractable” additionally means combinatorial adds local presentability; the published paragraph explicitly distinguishes that convention. Use the cofibrant-source and size conditions stated here for this criterion.

Assume weak equivalences are stable under filtered colimits in both bases, or C is strongly admissibly generated. Each base must separately be left proper or have a cofibrant tensor unit. Admissible generation and strong admissible generation have the meanings of Pavlov–Scholbach, Definition 2.1(i)–(ii): the domains and codomains of chosen generating cofibrations are respectively small or ℵ₀-compact relative to cell(Y ⊗_(product Σ_(n_r)) □_r s_r^(□ n_r)), for finite families of cofibrations s_r, positive multiplicities n_r, and arbitrary equivariant coefficients Y.

Assume the full transferred profilewise models on W-colored operads in C and D exist. Then F_Oper ⊣ G is a Quillen adjunction and is a Quillen equivalence when F ⊣ G is one. For an operad O cofibrant in that operad model, assume the relevant algebra operads are admissible with full transferred algebra models. The actual forward algebra adjunction

Alg_O(C) ⇄ Alg_(F_Oper O)(D)

is a Quillen equivalence. For every cofibrant O-algebra A, the canonical underlying comparison F(Q(U A)) → U(F_f A) is a weak equivalence. The free-extension argument includes the initial unit operad and the chosen unit replacement; the underlying algebra comparison is computed through the nullary enveloping-operad identifications. These are Theorem 8.10(i)–(ii), its proof, and formula (8.16).

There is also a distinct fibrant-target result, Theorem 8.10(iii): if P and G(P) are admissible, P is fibrant, and both bases admit rectification of the relevant operads, then the specified lift Alg_(G P)(C) ⇄ Alg_P(D) is a Quillen equivalence. Retain the standing hypotheses of Theorem 8.10 in this case as well.

### The projectively Σ-cofibrant semi-model variant

Use White–Yau's monoidal-model convention in Definition 2.1.1. Let C and D be cofibrantly generated such categories and F ⊣ G a weak symmetric monoidal Quillen equivalence as above. Fix a W-colored operad map f:O → G(P). Require O and P to be cofibrant in their projective symmetric-sequence models, and require the coefficientwise mate F(U O) → U P to be a weak equivalence at every profile, including the empty profile. Require every chosen generating cofibration in C to have a cofibrant domain.

White–Yau, Theorem 4.3.2 and Proposition 4.3.1, give the lifted Quillen equivalence between the transferred semi-model categories of O-algebras and P-algebras, together with the underlying comparison for cofibrant algebras. The coefficientwise mate here is a map of collections; F(U O) denotes entrywise application of F. Semi-model lifting and trivial-cofibration factorization retain the cofibrant-source restriction of Definition 2.2.1. This conclusion does not assert a full transferred model structure.

### Weak monoidal module comparison and scalar invariance

Let F ⊣ G be a weak monoidal Quillen equivalence of closed symmetric monoidal model categories, with both tensor units cofibrant. Use right modules for the Schwede–Shipley transport statements in this paragraph. Symmetry of the lax structure can be retained for the operadic applications. The monoid left adjoint F_Mon is the lift of §3.3 of Schwede–Shipley, *Equivalences of monoidal model categories*. A forgetful functor creating a model structure retains both conditions of Definition 3.2: weak equivalences and fibrations are created, and every cofibrant structured object is a retract of a cell object formed from free images of base cofibrations.

If the forgetful functors create model structures on monoids in both bases, F_Mon ⊣ G is itself a Quillen equivalence by Theorem 3.12(3). Retain those monoid models for the fibrant-target argument, which uses monoid cofibrant and fibrant replacements.

For a cofibrant associative monoid A in C, assume the forgetful functors create full module models over A and over F_Mon(A). Then the actual lifted adjunction Mod_A(C) ⇄ Mod_(F_Mon A)(D) is a Quillen equivalence. The right functor applies G and then restricts along the monoid unit A → G(F_Mon A). For cofibrant M, the comparison F(U M) → U(F_Module M), obtained from that module unit, is weak. Theorem 3.12(1), Proposition 5.1 and the retract argument in its proof supply these assertions.

For the fibrant-target version, require Quillen invariance in both bases in the sense of Definition 3.11: the module models exist for all monoids, and restriction and extension along every weak equivalence of monoids form a Quillen equivalence. For a fibrant target monoid B in D, retain the created full models over B and G(B). The specified lift Mod_(G B)(C) ⇄ Mod_B(D) is then a Quillen equivalence by Theorem 3.12(2). Its proof uses the commuting diagram of right Quillen restriction functors in §5.1, p.320. If G preserves weak equivalences of monoids and the module models are created for every monoid, the source also allows arbitrary B.

Definition 3.11 gives a sufficient condition for right-module Quillen invariance: M ⊗_R − preserves weak equivalences of left R-modules for every cofibrant right R-module M. The left-module form is Schwede–Shipley, *Algebras and modules in monoidal model categories*, Theorem 4.3, p.500. Retain the standing hypotheses of Theorem 4.1: a cofibrantly generated monoidal model category, every object small relative to the whole category, and the monoid axiom. If − ⊗_R N preserves weak equivalences of right R-modules for every cofibrant left R-module N, then any weak equivalence R → S induces the derived restriction/extension equivalence of module homotopy categories. The commutative algebra variant, Theorem 4.4, additionally requires a cofibrant tensor unit.

These module results retain their stated unit hypotheses. In particular, the two-cofibrant-unit comparison is not applied unchanged to a positive model whose tensor unit is noncofibrant. For the actual lifted Quillen functors, use the derived identity and composition constraints of [Quillen presentation comparisons and coherence](presentation-comparisons.md#full-derived-compositor-coherence). A comparison between scalar extension and a base-change lift additionally retains its actual point-set comparison square; individual Quillen equivalences alone do not specify that square.

### Strict commutative transport

For the strong route, retain the setup and standing hypotheses of Pavlov–Scholbach, Theorem 8.10, and require F to be strong symmetric oplax monoidal, with its induced structure compatible with the given G. Corollary 8.18 permits an operad O satisfying the projective collection cofibration condition U(η_O):U(1_C[1]) → U O, in place of cofibrancy of O as an operad. Assume the corresponding operads are admissible with full transferred algebra models.

For strict commutative monoids, apply this with the one-color operad Comm_C and require U(η_Comm) to be a projective symmetric-collection cofibration in every arity. In particular this includes the nullary component. Strong F gives its objectwise Comm transport to Comm_D. The resulting actual algebra lift is a Quillen equivalence when F ⊣ G is one, with the underlying comparison of Corollary 8.18. Cofibrancy of the tensor unit alone does not replace the projective collection condition.

For the weak route, choose an admissible operad E cofibrant as an operad in C, with an aritywise weak-equivalence augmentation E → Comm_C. Require an actual transported augmentation F_Oper(E) → Comm_D that is weak in every arity, including arity zero, and assume all algebra models used below are full transferred models. Retain the hypotheses of Theorem 8.10 for the middle algebra lift.

Apply the rectification criterion separately in each base. Each must satisfy the tractability and filtered-colimit-or-strong-admissible-generation hypotheses of Theorem 7.5. Require symmetric h-monoidality and symmetric flatness of the corresponding augmentation; global symmetric flatness of each base is a sufficient condition. Symmetric flatness means that the maps y □_(product Σ_(n_r)) □_r i_r^(□ n_r) are weak for the relevant equivariant weak component maps y and every finite family of cofibrations i_r with positive multiplicities n_r, as in Definition 2.1(vii). Keep the nullary weak-equivalence requirements on the augmentation maps as well.

The conclusion is the zigzag of Quillen equivalences

Alg_Comm(C) ← Alg_E(C) → Alg_(F_Oper E)(D) → Alg_Comm(D),

where the outside left Quillen functors are extension along the two augmentations and the middle functor is the actual operadic algebra lift. This uses Theorems 7.5 and 8.10; Proposition 9.1.1 records the E-infinity specialization. Retain the underlying derived comparisons for these individual legs. This construction does not identify their composite with a single strict-commutative left lift for a merely weak monoidal F.

## References

- Dmitri Pavlov and Jakob Scholbach, [*Admissibility and rectification of colored symmetric operads*](https://doi.org/10.1112/topo.12008), *Journal of Topology* **11** (2018), 559–601. Definition 2.1 and the tractability convention in §2; Proposition 6.3; Theorem 7.5; Definition 8.1, Theorem 8.10 and (8.11)–(8.16); Corollary 8.18; Proposition 9.1.1 (not read; unverified).
- Stefan Schwede and Brooke Shipley, [*Equivalences of monoidal model categories*](https://doi.org/10.2140/agt.2003.3.287), *Algebraic & Geometric Topology* **3** (2003), 287–334. Definitions 3.1–3.2 and 3.6, §3.3, Definition 3.11, Theorem 3.12, Proposition 5.1 and the proof in §5.1 (not read; unverified).
- Stefan Schwede and Brooke E. Shipley, [*Algebras and modules in monoidal model categories*](https://doi.org/10.1112/S002461150001220X), *Proceedings of the London Mathematical Society* (3) **80** (2000), 491–511. Theorem 4.1 and Theorems 4.3–4.4 (not read; unverified).
- David White and Donald Yau, [*Homotopical Adjoint Lifting Theorem*](https://doi.org/10.1007/s10485-019-09560-2), *Applied Categorical Structures* **27** (2019), 385–426. Definitions 2.1.1, 2.2.1, 2.3.6 and 3.3.4; equations (3.3.5)–(3.3.8); Proposition 4.3.1 and Theorem 4.3.2 (not read; unverified).
