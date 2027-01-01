/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from the ATLAS development in PR #6275:
https://github.com/facebookresearch/atlas-lean/blob/cf9dc0e690eabebfa763b01cf3492e08ef822c88/MathlibExt/AlgebraicTopology/ModelCategory/CofibrantlyGenerated/Equivalence.lean
The linked source has the same Meta copyright and ATLAS license as this file.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.CofibrantlyGeneratedFactorization
public import MathlibExt.AlgebraicTopology.ModelCategory.ReplacementData
public import MathlibExt.AlgebraicTopology.ModelCategory.SmallGenerator
public import MathlibExt.CategoryTheory.SmallObject.FullyFaithful
public import MathlibExt.CategoryTheory.SmallObject.IsoEligibility
public import MathlibExt.CategoryTheory.MorphismProperty.IndexEquivalence
public import MathlibExt.CategoryTheory.MorphismProperty.FunctorialFactorizationEquivalence
public import Mathlib.AlgebraicTopology.ModelCategory.Transport

/-!
# Original generation data through a genuine equivalence

The literal inverse images of original generator arrows are small at the
supplied working universe. The original cardinal and ordinal bottom remain
fixed. The given equivalence and normalized mapped-back family transport all
six eligibility fields. Chosen source factors remain the original target
values transported by the existing factor-equivalence API.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
universe w uC vC uD vD
open CategoryTheory Limits MorphismProperty Opposite

namespace HomotopicalAlgebra.CofibrantGenerationData.Equivalence

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]

/-- The strict image `P.strictMap e.inverse`, with no closure under isomorphisms. -/
def family (e : C ≌ D) (P : MorphismProperty D) : MorphismProperty C :=
  P.strictMap e.inverse

/-- If `P.IsSmall.{w}`, then `(P.strictMap e.inverse).IsSmall.{w}`. -/
theorem family_isSmall (e : C ≌ D) (P : MorphismProperty D) [P.IsSmall.{w}] :
    (family e P).IsSmall.{w} :=
  IsSmall.strictMap (inferInstance : P.IsSmall.{w}) e.inverse

/-- `(family e P).rlp = P.rlp.inverseImage e.functor` by the inverse–forward adjunction. -/
theorem family_rlp (e : C ≌ D) (P : MorphismProperty D) :
    (family e P).rlp = P.rlp.inverseImage e.functor :=
  strictMap_rlp_eq_inverseImage_rlp P e.inverse e.functor e.symm.toAdjunction

/-- `(family e P).strictMap e.functor ≤ P.isoClosure`, using the counit to compare arrows. -/
theorem mapped_family_le_isoClosure (e : C ≌ D) (P : MorphismProperty D) :
    (family e P).strictMap e.functor ≤ P.isoClosure := by
  intro X Y f hf
  cases hf with
  | map hf =>
    cases hf with
    | map hp =>
      refine ⟨_, _, _, hp, ⟨?_⟩⟩
      exact CategoryTheory.Arrow.isoMk (e.counitIso.app _).symm (e.counitIso.app _).symm (by
        simpa only [Functor.comp_map, Functor.id_map, Functor.id_obj,
          Functor.comp_obj, Iso.app_inv, Iso.symm_hom, Arrow.mk_left, Arrow.mk_right,
          Arrow.mk_hom] using
          (e.counitIso.inv.naturality _).symm)

/-- The union `P ⊔ (family e P).strictMap e.functor`, without taking its isomorphism closure. -/
def normalizedTarget (e : C ≌ D) (P : MorphismProperty D) : MorphismProperty D :=
  P ⊔ (family e P).strictMap e.functor

/-- If `P.IsSmall.{w}`, then `(normalizedTarget e P).IsSmall.{w}` by smallness of both summands. -/
theorem normalizedTarget_isSmall (e : C ≌ D) (P : MorphismProperty D) [P.IsSmall.{w}] :
    (normalizedTarget e P).IsSmall.{w} := by
  let _ : (family e P).IsSmall.{w} := family_isSmall e P
  let _ : ((family e P).strictMap e.functor).IsSmall.{w} :=
    IsSmall.strictMap (family_isSmall e P) e.functor
  rw [normalizedTarget, sup_eq_iSup]
  let _ (b : Bool) : (cond b P ((family e P).strictMap e.functor)).IsSmall.{w} := by
    cases b
    · exact inferInstanceAs (((family e P).strictMap e.functor).IsSmall.{w})
    · exact inferInstanceAs (P.IsSmall.{w})
  infer_instance

/-- The literal union satisfies `normalizedTarget e P ≤ P.isoClosure`; it need not equal the
closure. -/
theorem normalizedTarget_le_isoClosure (e : C ≌ D) (P : MorphismProperty D) :
    normalizedTarget e P ≤ P.isoClosure :=
  sup_le P.le_isoClosure (mapped_family_le_isoClosure e P)

/-- `family e P ≤ (normalizedTarget e P).inverseImage e.functor` by the second summand of the
union. -/
theorem family_le_normalized_inverseImage (e : C ≌ D) (P : MorphismProperty D) :
    family e P ≤ (normalizedTarget e P).inverseImage e.functor :=
  fun _ _ f hf => Or.inr (map_mem_strictMap _ _ f hf)

/-- `family e P f` iff `Arrow.mk f = Arrow.mk (e.inverse.map q.1.hom)` for some `q : P.toSet`. -/
theorem family_membership (e : C ≌ D) (P : MorphismProperty D) {X Y : C} (f : X ⟶ Y) :
    family e P f ↔ ∃ q : P.toSet,
      CategoryTheory.Arrow.mk f = CategoryTheory.Arrow.mk (e.inverse.map q.1.hom) := by
  constructor
  · intro hf
    cases hf with
    | map hp => exact ⟨⟨CategoryTheory.Arrow.mk _, hp⟩, rfl⟩
  · rintro ⟨q, hq⟩
    have h : family e P (e.inverse.map q.1.hom) := map_mem_strictMap P e.inverse _ q.2
    have hq' : (CategoryTheory.Arrow.mk f ∈ (family e P).toSet) :=
      hq.symm ▸ h
    exact hq'

/-- The isomorphism `f ≅ e.functor.mapArrow.obj (e.inverse.mapArrow.obj f)` induced by
`e.counitIso.symm`. -/
def originalGeneratorArrowIso (e : C ≌ D) (f : Arrow D) :
    f ≅ e.functor.mapArrow.obj (e.inverse.mapArrow.obj f) :=
  ((Functor.mapArrowFunctor D D).mapIso e.counitIso.symm).app f

/-- At `X = f.left` and `X = f.right`, the forward component is `e.counitIso.inv.app X` and the
inverse component is `e.counitIso.hom.app X`. -/
theorem originalGeneratorArrowIso_fields (e : C ≌ D) (f : Arrow D) :
    (originalGeneratorArrowIso e f).hom.left = e.counitIso.inv.app f.left ∧
      (originalGeneratorArrowIso e f).hom.right = e.counitIso.inv.app f.right ∧
      (originalGeneratorArrowIso e f).inv.left = e.counitIso.hom.app f.left ∧
      (originalGeneratorArrowIso e f).inv.right = e.counitIso.hom.app f.right := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The isomorphism `f ≅ e.inverse.mapArrow.obj (e.functor.mapArrow.obj f)` induced by
`e.unitIso`. -/
def sourceArrowIso (e : C ≌ D) (f : Arrow C) :
    f ≅ e.inverse.mapArrow.obj (e.functor.mapArrow.obj f) :=
  ((Functor.mapArrowFunctor C C).mapIso e.unitIso).app f

/-- At `X = f.left` and `X = f.right`, the forward component is `e.unitIso.hom.app X` and the
inverse component is `e.unitIso.inv.app X`. -/
theorem sourceArrowIso_fields (e : C ≌ D) (f : Arrow C) :
    (sourceArrowIso e f).hom.left = e.unitIso.hom.app f.left ∧
      (sourceArrowIso e f).hom.right = e.unitIso.hom.app f.right ∧
      (sourceArrowIso e f).inv.left = e.unitIso.inv.app f.left ∧
      (sourceArrowIso e f).inv.right = e.unitIso.inv.app f.right := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- `(family e P).map e.functor = P.isoClosure` for `map`, which closes the strict image under
isomorphisms. -/
theorem family_map_eq_isoClosure (e : C ≌ D) (P : MorphismProperty D) :
    (family e P).map e.functor = P.isoClosure := by
  have h : (family e P).map e.functor = (P.map e.inverse).map e.functor := by
    change (P.strictMap e.inverse).map e.functor = (P.map e.inverse).map e.functor
    rw [map_eq_isoClosure P e.inverse, map_isoClosure]
  rw [h, map_map, map_eq_of_iso P e.counitIso, map_id_eq_isoClosure]

/-- Taking the closure gives `(normalizedTarget e P).isoClosure = P.isoClosure`. -/
theorem normalizedTarget_isoClosure (e : C ≌ D) (P : MorphismProperty D) :
    (normalizedTarget e P).isoClosure = P.isoClosure := by
  apply le_antisymm
  · exact (isoClosure_le_iff _ _).mpr (normalizedTarget_le_isoClosure e P)
  · exact monotone_isoClosure (le_sup_left : P ≤ normalizedTarget e P)

/-- Obtain `LocallySmall.{w} C` from `LocallySmall.{w} D` and faithfulness of `e.functor`. The
field `hP.locallySmall` of `hP : P.IsCardinalForSmallObjectArgument κ` is a special case. -/
theorem source_locallySmall (e : C ≌ D) [LocallySmall.{w} D] : LocallySmall.{w} C :=
  locallySmall_of_faithful e.functor

/-- Transfer `HasPushouts D` along `e` to obtain `HasPushouts C`. The field `hP.hasPushouts` of
`hP : P.IsCardinalForSmallObjectArgument κ` is a special case. -/
theorem source_hasPushouts (e : C ≌ D) [HasPushouts D] : HasPushouts C :=
  Adjunction.hasColimitsOfShape_of_equivalence e.functor

/-- Transfer `HasCoproducts.{w} D` along `e` to obtain `HasCoproducts.{w} C`. The field
`hP.hasCoproducts` of `hP : P.IsCardinalForSmallObjectArgument κ` is a special case. -/
theorem source_hasCoproducts (e : C ≌ D) [HasCoproducts.{w} D] : HasCoproducts.{w} C := by
  intro J
  exact Adjunction.hasColimitsOfShape_of_equivalence e.functor

/-- Obtain `HasIterationOfShape κ.ord.ToType C` from `HasIterationOfShape κ.ord.ToType D` by
transferring colimits of that ordinal and of `Set.Iio j` at successor-limit stages `j`. No
regularity of `κ` is needed; the field `hP.hasIterationOfShape` of
`hP : P.IsCardinalForSmallObjectArgument κ` is a special case. -/
theorem source_hasIteration (e : C ≌ D) (κ : Cardinal.{w}) [OrderBot κ.ord.ToType]
    [h : HasIterationOfShape κ.ord.ToType D] : HasIterationOfShape κ.ord.ToType C :=
  { hasColimitsOfShape :=
      Adjunction.hasColimitsOfShape_of_equivalence e.functor
    hasColimitsOfShape_of_isSuccLimit := fun j hj => by
      let _ : HasColimitsOfShape (Set.Iio j) D :=
        h.hasColimitsOfShape_of_isSuccLimit j hj
      exact Adjunction.hasColimitsOfShape_of_equivalence e.functor }

section SameCardinal

variable (e : C ≌ D) (P : MorphismProperty D)
  (κ : Cardinal.{w}) [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (hP : P.IsCardinalForSmallObjectArgument κ)

include e P hP

/-- If `P.IsCardinalForSmallObjectArgument κ`, then `(normalizedTarget e
P).IsCardinalForSmallObjectArgument κ`. -/
theorem normalizedTarget_eligible :
    (normalizedTarget e P).IsCardinalForSmallObjectArgument κ := by
  let _ : P.IsCardinalForSmallObjectArgument κ := hP
  let _ : P.IsSmall.{w} := hP.isSmall
  let _ : (normalizedTarget e P).IsSmall.{w} := normalizedTarget_isSmall e P
  let _ : LocallySmall.{w} D := hP.locallySmall
  let _ : HasPushouts D := hP.hasPushouts
  let _ : HasCoproducts.{w} D := hP.hasCoproducts
  let _ : HasIterationOfShape κ.ord.ToType D := hP.hasIterationOfShape
  exact isCardinalForSmallObjectArgument_of_isoClosure
    (normalizedTarget e P) P κ (normalizedTarget_le_isoClosure e P)

/-- If `P.IsCardinalForSmallObjectArgument κ`, then `(family e P).IsCardinalForSmallObjectArgument
κ` with the same regularity and ordinal bottom. -/
theorem family_eligible : (family e P).IsCardinalForSmallObjectArgument κ := by
  let _ : P.IsSmall.{w} := hP.isSmall
  let _ : (family e P).IsSmall.{w} := family_isSmall e P
  let _ : LocallySmall.{w} D := hP.locallySmall
  let _ : HasPushouts D := hP.hasPushouts
  let _ : HasCoproducts.{w} D := hP.hasCoproducts
  let _ : HasIterationOfShape κ.ord.ToType D := hP.hasIterationOfShape
  let _ : LocallySmall.{w} C := source_locallySmall e
  let _ : HasPushouts C := source_hasPushouts e
  let _ : HasCoproducts.{w} C := source_hasCoproducts e
  let _ : HasIterationOfShape κ.ord.ToType C := source_hasIteration e κ
  let _ : (normalizedTarget e P).IsCardinalForSmallObjectArgument κ :=
    normalizedTarget_eligible e P κ hP
  exact IsCardinalForSmallObjectArgument.of_fullyFaithful
    e.functor (family e P) (normalizedTarget e P) κ
    (family_le_normalized_inverseImage e P)

end SameCardinal

/-- The morphism property `(weakEquivalences D).inverseImage e.functor` on `C`. Only the weak
equivalences of `D` are needed; a model structure on `D` is a special case. -/
def weakProperty [CategoryWithWeakEquivalences D] (e : C ≌ D) : MorphismProperty C :=
  (weakEquivalences D).inverseImage e.functor

/-- The morphism property `(cofibrations D).inverseImage e.functor` on `C`. Only the cofibrations
of `D` are needed; a model structure on `D` is a special case. -/
def cofibrationProperty [CategoryWithCofibrations D] (e : C ≌ D) : MorphismProperty C :=
  (cofibrations D).inverseImage e.functor

/-- The morphism property `(fibrations D).inverseImage e.functor` on `C`. Only the fibrations of
`D` are needed; a model structure on `D` is a special case. -/
def fibrationProperty [CategoryWithFibrations D] (e : C ≌ D) : MorphismProperty C :=
  (fibrations D).inverseImage e.functor

section ModelAndData

variable [ModelCategory D]

/-- Apply `ModelCategory.transport e` using `cofibrationProperty e`, `fibrationProperty e`, and
`weakProperty e` as the classes on `C`. -/
@[instance_reducible]
def modelCategory (e : C ≌ D) : ModelCategory C := by
  letI : CategoryWithCofibrations C := ⟨cofibrationProperty e⟩
  letI : CategoryWithFibrations C := ⟨fibrationProperty e⟩
  letI : CategoryWithWeakEquivalences C := ⟨weakProperty e⟩
  exact ModelCategory.transport e rfl rfl rfl

/-- In `modelCategory e`, each class on `C` (weak equivalences, cofibrations, fibrations, and both
trivial classes) equals its corresponding class on `D` pulled back by `inverseImage
e.functor`. -/
theorem model_five_classes (e : C ≌ D) :
    letI : ModelCategory C := modelCategory e
    weakEquivalences C = (weakEquivalences D).inverseImage e.functor ∧
      cofibrations C = (cofibrations D).inverseImage e.functor ∧
      fibrations C = (fibrations D).inverseImage e.functor ∧
      trivialCofibrations C = (trivialCofibrations D).inverseImage e.functor ∧
      trivialFibrations C = (trivialFibrations D).inverseImage e.functor := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

variable {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (e : C ≌ D) (d : CofibrantGenerationData D κ)

/-- The datum `CofibrantGenerationData C κ` has `I := family e d.I` and `J := family e d.J` in
`modelCategory e`. -/
def generationData :
    letI : ModelCategory C := modelCategory e
    CofibrantGenerationData C κ := by
  letI : ModelCategory C := modelCategory e
  exact
    { I := family e d.I
      J := family e d.J
      I_smallObject := family_eligible e d.I κ d.I_smallObject
      J_smallObject := family_eligible e d.J κ d.J_smallObject
      I_rlp := by
        rw [family_rlp, d.I_rlp]
        rfl
      J_rlp := by
        rw [family_rlp, d.J_rlp]
        rfl }

/-- `(generationData e d).I = d.I.strictMap e.inverse`. -/
theorem generationData_I :
    letI : ModelCategory C := modelCategory e
    (generationData e d).I = d.I.strictMap e.inverse := rfl

/-- `(generationData e d).J = d.J.strictMap e.inverse`. -/
theorem generationData_J :
    letI : ModelCategory C := modelCategory e
    (generationData e d).J = d.J.strictMap e.inverse := rfl

/-- The eligibility field `(generationData e d).I_smallObject` is `family_eligible e d.I κ
d.I_smallObject`. -/
theorem generationData_I_smallObject :
    letI : ModelCategory C := modelCategory e
    (generationData e d).I_smallObject = family_eligible e d.I κ d.I_smallObject := rfl

/-- The eligibility field `(generationData e d).J_smallObject` is `family_eligible e d.J κ
d.J_smallObject`. -/
theorem generationData_J_smallObject :
    letI : ModelCategory C := modelCategory e
    (generationData e d).J_smallObject = family_eligible e d.J κ d.J_smallObject := rfl

/-- `(generationData e d).I.rlp = trivialFibrations C` in `modelCategory e`. -/
theorem generationData_I_rlp :
    letI : ModelCategory C := modelCategory e
    (generationData e d).I.rlp = trivialFibrations C := by
  let _ : ModelCategory C := modelCategory e
  exact (generationData e d).I_rlp

/-- `(generationData e d).J.rlp = fibrations C` in `modelCategory e`. -/
theorem generationData_J_rlp :
    letI : ModelCategory C := modelCategory e
    (generationData e d).J.rlp = fibrations C := by
  let _ : ModelCategory C := modelCategory e
  exact (generationData e d).J_rlp

/-- `(generationData e d).I.rlp.llp = cofibrations C` in `modelCategory e`. -/
theorem generationData_I_left :
    letI : ModelCategory C := modelCategory e
    (generationData e d).I.rlp.llp = cofibrations C := by
  let _ : ModelCategory C := modelCategory e
  rw [(generationData e d).I_rlp, trivialFibrations_llp]

/-- `(generationData e d).J.rlp.llp = trivialCofibrations C` in `modelCategory e`. -/
theorem generationData_J_left :
    letI : ModelCategory C := modelCategory e
    (generationData e d).J.rlp.llp = trivialCofibrations C := by
  let _ : ModelCategory C := modelCategory e
  rw [(generationData e d).J_rlp, fibrations_llp]

/-- The chosen I factorization on `C` is `d.cofibrantFactorizationData.ofEquivalence e`. -/
def cofibrantFactorizationData :
    letI : ModelCategory C := modelCategory e
    FunctorialFactorizationData (cofibrations C) (trivialFibrations C) := by
  let _ : ModelCategory C := modelCategory e
  exact d.cofibrantFactorizationData.ofEquivalence e

/-- The chosen J factorization on `C` is `d.fibrantFactorizationData.ofEquivalence e`. -/
def fibrantFactorizationData :
    letI : ModelCategory C := modelCategory e
    FunctorialFactorizationData (trivialCofibrations C) (fibrations C) := by
  let _ : ModelCategory C := modelCategory e
  exact d.fibrantFactorizationData.ofEquivalence e

/-- `cofibrantFactorizationData e d = d.cofibrantFactorizationData.ofEquivalence e` as full
factorization records. -/
theorem cofibrantFactorizationData_eq_original :
    letI : ModelCategory C := modelCategory e
    cofibrantFactorizationData e d = d.cofibrantFactorizationData.ofEquivalence e := rfl

/-- `fibrantFactorizationData e d = d.fibrantFactorizationData.ofEquivalence e` as full
factorization records. -/
theorem fibrantFactorizationData_eq_original :
    letI : ModelCategory C := modelCategory e
    fibrantFactorizationData e d = d.fibrantFactorizationData.ofEquivalence e := rfl

/-- The middle functor of `cofibrantFactorizationData e d` is `(e.functor.mapArrow ⋙
d.cofibrantFactorizationData.Z ⋙ e.inverse)`. -/
theorem cofibrantFactorizationData_Z :
    (cofibrantFactorizationData e d).Z =
      e.functor.mapArrow ⋙ d.cofibrantFactorizationData.Z ⋙ e.inverse := rfl

/-- The middle functor of `fibrantFactorizationData e d` is `(e.functor.mapArrow ⋙
d.fibrantFactorizationData.Z ⋙ e.inverse)`. -/
theorem fibrantFactorizationData_Z :
    (fibrantFactorizationData e d).Z =
      e.functor.mapArrow ⋙ d.fibrantFactorizationData.Z ⋙ e.inverse := rfl

/-- For `F := d.cofibrantFactorizationData` and `a := e.functor.mapArrow.obj f`, the inclusion at
`f` is `e.unitIso.hom.app f.left ≫ e.inverse.map (F.i.app a)`. -/
theorem cofibrantFactorizationData_i_function :
    (cofibrantFactorizationData e d).i.app =
      (fun f : Arrow C => e.unitIso.hom.app f.left ≫
        e.inverse.map (d.cofibrantFactorizationData.i.app (e.functor.mapArrow.obj f))) := rfl

/-- For `F := d.cofibrantFactorizationData` and `a := e.functor.mapArrow.obj f`, the projection at
`f` is `e.inverse.map (F.p.app a) ≫ e.unitIso.inv.app f.right`. -/
theorem cofibrantFactorizationData_p_function :
    (cofibrantFactorizationData e d).p.app =
      (fun f : Arrow C =>
        e.inverse.map (d.cofibrantFactorizationData.p.app (e.functor.mapArrow.obj f)) ≫
          e.unitIso.inv.app f.right) := rfl

/-- For `F := d.fibrantFactorizationData` and `a := e.functor.mapArrow.obj f`, the inclusion at
`f` is `e.unitIso.hom.app f.left ≫ e.inverse.map (F.i.app a)`. -/
theorem fibrantFactorizationData_i_function :
    (fibrantFactorizationData e d).i.app =
      (fun f : Arrow C => e.unitIso.hom.app f.left ≫
        e.inverse.map (d.fibrantFactorizationData.i.app (e.functor.mapArrow.obj f))) := rfl

/-- For `F := d.fibrantFactorizationData` and `a := e.functor.mapArrow.obj f`, the projection at
`f` is `e.inverse.map (F.p.app a) ≫ e.unitIso.inv.app f.right`. -/
theorem fibrantFactorizationData_p_function :
    (fibrantFactorizationData e d).p.app =
      (fun f : Arrow C =>
        e.inverse.map (d.fibrantFactorizationData.p.app (e.functor.mapArrow.obj f)) ≫
          e.unitIso.inv.app f.right) := rfl

/-- For `F := d.cofibrantFactorizationData`, the middle map on an Arrow square `a` is
`e.inverse.map (F.Z.map (e.functor.mapArrow.map a))`. -/
theorem cofibrantFactorizationData_map {f g : Arrow C} (a : f ⟶ g) :
    (cofibrantFactorizationData e d).Z.map a =
      e.inverse.map (d.cofibrantFactorizationData.Z.map (e.functor.mapArrow.map a)) := rfl

/-- For `F := d.fibrantFactorizationData`, the middle map on an Arrow square `a` is `e.inverse.map
(F.Z.map (e.functor.mapArrow.map a))`. -/
theorem fibrantFactorizationData_map {f g : Arrow C} (a : f ⟶ g) :
    (fibrantFactorizationData e d).Z.map a =
      e.inverse.map (d.fibrantFactorizationData.Z.map (e.functor.mapArrow.map a)) := rfl

/-- The isomorphism `(cofibrantFactorizationData e d).Z ⋙ e.functor ≅ e.functor.mapArrow ⋙
d.cofibrantFactorizationData.Z`, with component given by the counit at the target middle
object. -/
def cofibrantZComparisonIso :
    (cofibrantFactorizationData e d).Z ⋙ e.functor ≅ e.functor.mapArrow ⋙
      d.cofibrantFactorizationData.Z :=
  d.cofibrantFactorizationData.ofEquivalenceZComparisonIso e

/-- The isomorphism `(fibrantFactorizationData e d).Z ⋙ e.functor ≅ e.functor.mapArrow ⋙
d.fibrantFactorizationData.Z`, with component given by the counit at the target middle object. -/
def fibrantZComparisonIso :
    (fibrantFactorizationData e d).Z ⋙ e.functor ≅ e.functor.mapArrow ⋙
      d.fibrantFactorizationData.Z :=
  d.fibrantFactorizationData.ofEquivalenceZComparisonIso e

/-- Writing `z := (cofibrantZComparisonIso e d).hom.app f` and `a := e.functor.mapArrow.obj f`,
`e.functor.map ((cofibrantFactorizationData e d).i.app f) ≫ z =
d.cofibrantFactorizationData.i.app a`. -/
theorem cofibrant_mapped_i (f : Arrow C) :
    e.functor.map ((cofibrantFactorizationData e d).i.app f) ≫
      (cofibrantZComparisonIso e d).hom.app f =
      d.cofibrantFactorizationData.i.app (e.functor.mapArrow.obj f) :=
  d.cofibrantFactorizationData.ofEquivalence_mapped_i e f

/-- Writing `z := (cofibrantZComparisonIso e d).hom.app f` and `a := e.functor.mapArrow.obj f`, `z
≫ d.cofibrantFactorizationData.p.app a = e.functor.map ((cofibrantFactorizationData e d).p.app
f)`. -/
theorem cofibrant_mapped_p (f : Arrow C) :
    (cofibrantZComparisonIso e d).hom.app f ≫
      d.cofibrantFactorizationData.p.app (e.functor.mapArrow.obj f) =
      e.functor.map ((cofibrantFactorizationData e d).p.app f) :=
  d.cofibrantFactorizationData.ofEquivalence_mapped_p e f

/-- Writing `z := (fibrantZComparisonIso e d).hom.app f` and `a := e.functor.mapArrow.obj f`,
`e.functor.map ((fibrantFactorizationData e d).i.app f) ≫ z = d.fibrantFactorizationData.i.app
a`. -/
theorem fibrant_mapped_i (f : Arrow C) :
    e.functor.map ((fibrantFactorizationData e d).i.app f) ≫
      (fibrantZComparisonIso e d).hom.app f =
      d.fibrantFactorizationData.i.app (e.functor.mapArrow.obj f) :=
  d.fibrantFactorizationData.ofEquivalence_mapped_i e f

/-- Writing `z := (fibrantZComparisonIso e d).hom.app f` and `a := e.functor.mapArrow.obj f`, `z ≫
d.fibrantFactorizationData.p.app a = e.functor.map ((fibrantFactorizationData e d).p.app f)`. -/
theorem fibrant_mapped_p (f : Arrow C) :
    (fibrantZComparisonIso e d).hom.app f ≫
      d.fibrantFactorizationData.p.app (e.functor.mapArrow.obj f) =
      e.functor.map ((fibrantFactorizationData e d).p.app f) :=
  d.fibrantFactorizationData.ofEquivalence_mapped_p e f

/-- For `F := d.cofibrantFactorizationData`, the middle object at `f` is `e.inverse.obj (F.Z.obj
(e.functor.mapArrow.obj f))`. -/
theorem cofibrantFactorizationData_object_function :
    (fun f : Arrow C => (cofibrantFactorizationData e d).Z.obj f) =
      (fun f : Arrow C => e.inverse.obj
        (d.cofibrantFactorizationData.Z.obj (e.functor.mapArrow.obj f))) := rfl

/-- `(cofibrantZComparisonIso e d).hom.app f` equals `e.counitIso.hom.app
(d.cofibrantFactorizationData.Z.obj (e.functor.mapArrow.obj f))`. -/
theorem cofibrantZComparisonIso_component (f : Arrow C) :
    (cofibrantZComparisonIso e d).hom.app f =
      e.counitIso.hom.app (d.cofibrantFactorizationData.Z.obj (e.functor.mapArrow.obj f)) := rfl

/-- `(cofibrantZComparisonIso e d).inv.app f` equals `e.counitIso.inv.app
(d.cofibrantFactorizationData.Z.obj (e.functor.mapArrow.obj f))`. -/
theorem cofibrantZComparisonIso_inverse_component (f : Arrow C) :
    (cofibrantZComparisonIso e d).inv.app f =
      e.counitIso.inv.app (d.cofibrantFactorizationData.Z.obj (e.functor.mapArrow.obj f)) := rfl

/-- For `F := d.fibrantFactorizationData`, the middle object at `f` is `e.inverse.obj (F.Z.obj
(e.functor.mapArrow.obj f))`. -/
theorem fibrantFactorizationData_object_function :
    (fun f : Arrow C => (fibrantFactorizationData e d).Z.obj f) =
      (fun f : Arrow C => e.inverse.obj
        (d.fibrantFactorizationData.Z.obj (e.functor.mapArrow.obj f))) := rfl

/-- `(fibrantZComparisonIso e d).hom.app f` equals `e.counitIso.hom.app
(d.fibrantFactorizationData.Z.obj (e.functor.mapArrow.obj f))`. -/
theorem fibrantZComparisonIso_component (f : Arrow C) :
    (fibrantZComparisonIso e d).hom.app f =
      e.counitIso.hom.app (d.fibrantFactorizationData.Z.obj (e.functor.mapArrow.obj f)) := rfl

/-- `(fibrantZComparisonIso e d).inv.app f` equals `e.counitIso.inv.app
(d.fibrantFactorizationData.Z.obj (e.functor.mapArrow.obj f))`. -/
theorem fibrantZComparisonIso_inverse_component (f : Arrow C) :
    (fibrantZComparisonIso e d).inv.app f =
      e.counitIso.inv.app (d.fibrantFactorizationData.Z.obj (e.functor.mapArrow.obj f)) := rfl

/-- Apply `CofibrantReplacementData.ofFunctorialFactorization` to `cofibrantFactorizationData e
d`. -/
def cofibrantReplacementData :
    letI : ModelCategory C := modelCategory e
    CofibrantReplacementData (C := C) := by
  letI : ModelCategory C := modelCategory e
  exact CofibrantReplacementData.ofFunctorialFactorization (cofibrantFactorizationData e d)

/-- Apply `FibrantReplacementData.ofFunctorialFactorization` to `fibrantFactorizationData e d`. -/
def fibrantReplacementData :
    letI : ModelCategory C := modelCategory e
    FibrantReplacementData (C := C) := by
  letI : ModelCategory C := modelCategory e
  exact FibrantReplacementData.ofFunctorialFactorization (fibrantFactorizationData e d)

/-- `Q.obj X` is `e.inverse.obj (F.Z.obj (e.functor.mapArrow.obj (Arrow.mk (initial.to X))))` for
`F := d.cofibrantFactorizationData`. -/
theorem cofibrantReplacementData_Q_obj (X : C) :
    letI : ModelCategory C := modelCategory e
    (cofibrantReplacementData e d).Q.obj X =
      e.inverse.obj (d.cofibrantFactorizationData.Z.obj
        (e.functor.mapArrow.obj (CategoryTheory.Arrow.mk (initial.to X)))) := rfl

/-- `R.obj X` is `e.inverse.obj (F.Z.obj (e.functor.mapArrow.obj (Arrow.mk (terminal.from X))))`
for `F := d.fibrantFactorizationData`. -/
theorem fibrantReplacementData_R_obj (X : C) :
    letI : ModelCategory C := modelCategory e
    (fibrantReplacementData e d).R.obj X =
      e.inverse.obj (d.fibrantFactorizationData.Z.obj
        (e.functor.mapArrow.obj (CategoryTheory.Arrow.mk (terminal.from X)))) := rfl

/-- For `φ := Arrow.homMk (𝟙 _) f _` on initial arrows, `Q.map f = e.inverse.map (F.Z.map
(e.functor.mapArrow.map φ))`, where `F := d.cofibrantFactorizationData`. -/
theorem cofibrantReplacementData_Q_map {X Y : C} (f : X ⟶ Y) :
    letI : ModelCategory C := modelCategory e
    (cofibrantReplacementData e d).Q.map f =
      e.inverse.map (d.cofibrantFactorizationData.Z.map (e.functor.mapArrow.map
        (CategoryTheory.Arrow.homMk (𝟙 (⊥_ C)) f (by
          exact CofibrantReplacementData.initialMap.naturality f)))) := rfl

/-- For `φ := Arrow.homMk f (𝟙 _) _` on terminal arrows, `R.map f = e.inverse.map (F.Z.map
(e.functor.mapArrow.map φ))`, where `F := d.fibrantFactorizationData`. -/
theorem fibrantReplacementData_R_map {X Y : C} (f : X ⟶ Y) :
    letI : ModelCategory C := modelCategory e
    (fibrantReplacementData e d).R.map f =
      e.inverse.map (d.fibrantFactorizationData.Z.map (e.functor.mapArrow.map
        (CategoryTheory.Arrow.homMk f (𝟙 (⊤_ C)) (by
          exact FibrantReplacementData.terminalMap.naturality f)))) := rfl

/-- For `a := e.functor.mapArrow.obj (Arrow.mk (initial.to X))` and `F :=
d.cofibrantFactorizationData`, `q.app X = e.inverse.map (F.p.app a) ≫ e.unitIso.inv.app X`. -/
theorem cofibrantReplacementData_q_app (X : C) :
    letI : ModelCategory C := modelCategory e
    (cofibrantReplacementData e d).q.app X =
      e.inverse.map (d.cofibrantFactorizationData.p.app
        (e.functor.mapArrow.obj (CategoryTheory.Arrow.mk (initial.to X)))) ≫
          e.unitIso.inv.app X := rfl

/-- For `a := e.functor.mapArrow.obj (Arrow.mk (terminal.from X))` and `F :=
d.fibrantFactorizationData`, `r.app X = e.unitIso.hom.app X ≫ e.inverse.map (F.i.app a)`. -/
theorem fibrantReplacementData_r_app (X : C) :
    letI : ModelCategory C := modelCategory e
    (fibrantReplacementData e d).r.app X =
      e.unitIso.hom.app X ≫ e.inverse.map (d.fibrantFactorizationData.i.app
        (e.functor.mapArrow.obj (CategoryTheory.Arrow.mk (terminal.from X)))) := rfl

end ModelAndData

end HomotopicalAlgebra.CofibrantGenerationData.Equivalence
