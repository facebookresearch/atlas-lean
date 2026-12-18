/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.ChosenReplacementCoherence
public import MathlibExt.AlgebraicTopology.ModelCategory.HomotopyCategory
public import MathlibExt.AlgebraicTopology.ModelCategory.QuillenEquivalence
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic

/-!
# The original Quillen test and the chosen derived adjunction

For the supplied separate Q and R replacements, the two original unit and
counit words characterize the original Quillen equivalence test. They also
characterize invertibility of the constructed derived unit and counit.

Weak-equivalence detection follows from saturation in a model category.
No saturation, equivalence, unit or counit outcome is an additional premise.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

universe uC uD vC vD

open CategoryTheory

namespace HomotopicalAlgebra.ChosenReplacementQuillenCriterion

open ChosenReplacementDerivedAdjunction ChosenReplacementCoherence

variable {C : Type uC} [Category.{vC} C] [ModelCategory C]
  {D : Type uD} [Category.{vD} D] [ModelCategory D]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [adj.IsQuillenAdjunction]
  (q : CofibrantReplacementData (C := C)) (r : FibrantReplacementData (C := D))

/-- For all `X : C` and `Y : D`, respectively, `adj.unit.app (q.Q.obj X) ≫ R.map (r.r.app (L.obj
(q.Q.obj X)))` and `L.map (q.q.app (R.obj (r.R.obj Y))) ≫ adj.counit.app (r.R.obj Y)` are weak
equivalences. -/
def OriginalWords : Prop :=
  (∀ X : C, weakEquivalences C
    (adj.unit.app (q.Q.obj X) ≫ R.map (r.r.app (L.obj (q.Q.obj X))))) ∧
  (∀ Y : D, weakEquivalences D
    (L.map (q.q.app (R.obj (r.R.obj Y))) ≫ adj.counit.app (r.R.obj Y)))

/-- The chosen derived unit at the image of `X` is invertible iff `adj.unit.app (q.Q.obj X) ≫
R.map (r.r.app (L.obj (q.Q.obj X)))` is weak in `C`. -/
theorem unit_isIso_iff_original_word_weak (X : C) :
    IsIso ((chosenAdjunction adj q r).unit.app ((projection C).obj X)) ↔
      weakEquivalences C
        (adj.unit.app (q.Q.obj X) ≫ R.map (r.r.app (L.obj (q.Q.obj X)))) := by
  let i := sourceReplacementIso q X
  let eta := (chosenAdjunction adj q r).unit.app ((projection C).obj X)
  let w : q.Q.obj X ⟶ R.obj (r.R.obj (L.obj (q.Q.obj X))) :=
    adj.unit.app (q.Q.obj X) ≫ R.map (r.r.app (L.obj (q.Q.obj X)))
  let t : (projection C).obj (q.Q.obj X) ⟶
      (right adj r).obj ((left adj q).obj ((projection C).obj X)) := (projection C).map w
  have ht : eta = i.inv ≫ t := unit_original_inverse adj q r X
  have h₀ : IsIso eta ↔ IsIso (i.inv ≫ t) :=
    ⟨fun h => ht ▸ h, fun h => ht.symm ▸ h⟩
  have h₁ : IsIso (i.inv ≫ t) ↔ IsIso t := isIso_comp_left_iff i.inv t
  have h₂ : IsIso t ↔ weakEquivalences C w :=
    (weakEquivalence_iff_isIso_map_of_isLocalization (projection C) w).symm
  exact h₀.trans (h₁.trans h₂)

/-- The chosen derived counit at the image of `Y` is invertible iff `L.map (q.q.app (R.obj
(r.R.obj Y))) ≫ adj.counit.app (r.R.obj Y)` is weak in `D`. -/
theorem counit_isIso_iff_original_word_weak (Y : D) :
    IsIso ((chosenAdjunction adj q r).counit.app ((projection D).obj Y)) ↔
      weakEquivalences D
        (L.map (q.q.app (R.obj (r.R.obj Y))) ≫ adj.counit.app (r.R.obj Y)) := by
  let i := targetReplacementIso r Y
  let epsilon := (chosenAdjunction adj q r).counit.app ((projection D).obj Y)
  let w : L.obj (q.Q.obj (R.obj (r.R.obj Y))) ⟶ r.R.obj Y :=
    L.map (q.q.app (R.obj (r.R.obj Y))) ≫ adj.counit.app (r.R.obj Y)
  let t : (left adj q).obj ((right adj r).obj ((projection D).obj Y)) ⟶
      (projection D).obj (r.R.obj Y) := (projection D).map w
  have ht : epsilon = t ≫ i.inv := counit_original_inverse adj q r Y
  have h₀ : IsIso epsilon ↔ IsIso (t ≫ i.inv) :=
    ⟨fun h => ht ▸ h, fun h => ht.symm ▸ h⟩
  have h₁ : IsIso (t ≫ i.inv) ↔ IsIso t := isIso_comp_right_iff t i.inv
  have h₂ : IsIso t ↔ weakEquivalences D w :=
    (weakEquivalence_iff_isIso_map_of_isLocalization (projection D) w).symm
  exact h₀.trans (h₁.trans h₂)

/-- The chosen derived unit is an isomorphism of functors iff `adj.unit.app (q.Q.obj X) ≫ R.map
(r.r.app (L.obj (q.Q.obj X)))` is weak for every `X : C`. -/
theorem unit_isIso_iff_original_words :
    IsIso (chosenAdjunction adj q r).unit ↔
      ∀ X : C, weakEquivalences C
        (adj.unit.app (q.Q.obj X) ≫ R.map (r.r.app (L.obj (q.Q.obj X)))) := by
  constructor
  · intro h X
    let : IsIso (chosenAdjunction adj q r).unit := h
    exact (unit_isIso_iff_original_word_weak adj q r X).mp inferInstance
  · intro h
    let : ∀ A : (weakEquivalences C).Localization,
        IsIso ((chosenAdjunction adj q r).unit.app A) := by
      intro A
      have hi := (unit_isIso_iff_original_word_weak adj q r
        ((projection C).objPreimage A)).mpr (h ((projection C).objPreimage A))
      exact (NatTrans.isIso_app_iff_of_iso (chosenAdjunction adj q r).unit
        ((projection C).objObjPreimageIso A)).mp hi
    exact NatIso.isIso_of_isIso_app (chosenAdjunction adj q r).unit

/-- The chosen derived counit is an isomorphism of functors iff `L.map (q.q.app (R.obj (r.R.obj
Y))) ≫ adj.counit.app (r.R.obj Y)` is weak for every `Y : D`. -/
theorem counit_isIso_iff_original_words :
    IsIso (chosenAdjunction adj q r).counit ↔
      ∀ Y : D, weakEquivalences D
        (L.map (q.q.app (R.obj (r.R.obj Y))) ≫ adj.counit.app (r.R.obj Y)) := by
  constructor
  · intro h Y
    let : IsIso (chosenAdjunction adj q r).counit := h
    exact (counit_isIso_iff_original_word_weak adj q r Y).mp inferInstance
  · intro h
    let : ∀ A : (weakEquivalences D).Localization,
        IsIso ((chosenAdjunction adj q r).counit.app A) := by
      intro A
      have hi := (counit_isIso_iff_original_word_weak adj q r
        ((projection D).objPreimage A)).mpr (h ((projection D).objPreimage A))
      exact (NatTrans.isIso_app_iff_of_iso (chosenAdjunction adj q r).counit
        ((projection D).objObjPreimageIso A)).mp hi
    exact NatIso.isIso_of_isIso_app (chosenAdjunction adj q r).counit

/-- If `OriginalWords adj q r` holds, then `((chosenAdjunction adj q r).homEquiv X Y) f` is an
isomorphism iff `f` is, for all localized objects `X`, `Y` and arrows `f : (left adj q).obj X ⟶
Y`. -/
theorem homEquiv_isIso_iff (h : OriginalWords adj q r)
    (X : (weakEquivalences C).Localization) (Y : (weakEquivalences D).Localization)
    (f : (left adj q).obj X ⟶ Y) :
    IsIso ((chosenAdjunction adj q r).homEquiv X Y f) ↔ IsIso f := by
  let : IsIso (chosenAdjunction adj q r).unit :=
    (unit_isIso_iff_original_words adj q r).mpr h.1
  let : IsIso (chosenAdjunction adj q r).counit :=
    (counit_isIso_iff_original_words adj q r).mpr h.2
  let : (right adj r).IsEquivalence :=
    (chosenAdjunction adj q r).toEquivalence.isEquivalence_inverse
  have he : (chosenAdjunction adj q r).homEquiv X Y f =
      (chosenAdjunction adj q r).unit.app X ≫ (right adj r).map f :=
    (chosenAdjunction adj q r).homEquiv_unit X Y f
  have h₀ : IsIso ((chosenAdjunction adj q r).homEquiv X Y f) ↔
      IsIso ((chosenAdjunction adj q r).unit.app X ≫ (right adj r).map f) :=
    ⟨fun h => he ▸ h, fun h => he.symm ▸ h⟩
  have h₁ : IsIso ((chosenAdjunction adj q r).unit.app X ≫ (right adj r).map f) ↔
      IsIso ((right adj r).map f) :=
    isIso_comp_left_iff ((chosenAdjunction adj q r).unit.app X) ((right adj r).map f)
  exact h₀.trans (h₁.trans (isIso_iff_of_reflects_iso f (right adj r)))

/-- The adjunction `adj` is a Quillen equivalence iff the unit composite `adj.unit.app (q.Q.obj
X) ≫ R.map (r.r.app (L.obj (q.Q.obj X)))` is weak for every `X : C` and the counit composite
`L.map (q.q.app (R.obj (r.R.obj Y))) ≫ adj.counit.app (r.R.obj Y)` is weak for every `Y : D`. -/
theorem isQuillenEquivalence_iff_original_words :
    adj.IsQuillenEquivalence ↔ OriginalWords adj q r := by
  constructor
  · intro h
    let : adj.IsQuillenEquivalence := h
    constructor
    · intro X
      let : IsCofibrant (q.Q.obj X) := q.q_cofibrant X
      let : IsFibrant (r.R.obj (L.obj (q.Q.obj X))) := r.r_fibrant (L.obj (q.Q.obj X))
      let f : L.obj (q.Q.obj X) ⟶ r.R.obj (L.obj (q.Q.obj X)) :=
        r.r.app (L.obj (q.Q.obj X))
      have hf : weakEquivalences C
          (adj.homEquiv (q.Q.obj X) (r.R.obj (L.obj (q.Q.obj X))) f) :=
        (Adjunction.IsQuillenEquivalence.homEquiv_weakEquivalence_iff (adj := adj) f).mp
          (r.r_trivialCofibration (L.obj (q.Q.obj X))).2
      exact hf
    · intro Y
      let : IsCofibrant (q.Q.obj (R.obj (r.R.obj Y))) := q.q_cofibrant (R.obj (r.R.obj Y))
      let : IsFibrant (r.R.obj Y) := r.r_fibrant Y
      let g : q.Q.obj (R.obj (r.R.obj Y)) ⟶ R.obj (r.R.obj Y) :=
        q.q.app (R.obj (r.R.obj Y))
      let f := (adj.homEquiv (q.Q.obj (R.obj (r.R.obj Y))) (r.R.obj Y)).symm g
      have hg : weakEquivalences C
          (adj.homEquiv (q.Q.obj (R.obj (r.R.obj Y))) (r.R.obj Y) f) := by
        change weakEquivalences C
          (adj.homEquiv (q.Q.obj (R.obj (r.R.obj Y))) (r.R.obj Y)
            ((adj.homEquiv (q.Q.obj (R.obj (r.R.obj Y))) (r.R.obj Y)).symm g))
        rw [Equiv.apply_symm_apply]
        exact (q.q_trivialFibration (R.obj (r.R.obj Y))).2
      exact (Adjunction.IsQuillenEquivalence.homEquiv_weakEquivalence_iff
        (adj := adj) f).mpr hg
  · intro h
    refine { homEquiv_weakEquivalence_iff := ?_ }
    intro X Y _ _ f
    let : IsIso ((leftComparison adj q).app X) := leftComparison_isIso adj q X
    let : IsIso ((rightComparison adj r).app Y) := rightComparison_isIso adj r Y
    have he := homEquiv_source_map adj q r X Y f
    have h₀ : weakEquivalences D f ↔ IsIso ((projection D).map f) :=
      weakEquivalence_iff_isIso_map_of_isLocalization (projection D) f
    have h₁ : IsIso ((projection D).map f) ↔
        IsIso ((leftComparison adj q).app X ≫ (projection D).map f) :=
      (isIso_comp_left_iff ((leftComparison adj q).app X) ((projection D).map f)).symm
    have h₂ : IsIso ((leftComparison adj q).app X ≫ (projection D).map f) ↔
        IsIso ((chosenAdjunction adj q r).homEquiv ((projection C).obj X) ((projection D).obj Y)
          ((leftComparison adj q).app X ≫ (projection D).map f)) :=
      (homEquiv_isIso_iff adj q r h _ _ _).symm
    have h₃ :
        IsIso ((chosenAdjunction adj q r).homEquiv ((projection C).obj X) ((projection D).obj Y)
          ((leftComparison adj q).app X ≫ (projection D).map f)) ↔
        IsIso ((projection C).map (adj.homEquiv X Y f) ≫ (rightComparison adj r).app Y) :=
      ⟨fun h => he ▸ h, fun h => he.symm ▸ h⟩
    have h₄ : IsIso ((projection C).map (adj.homEquiv X Y f) ≫
          (rightComparison adj r).app Y) ↔ IsIso ((projection C).map (adj.homEquiv X Y f)) :=
      isIso_comp_right_iff ((projection C).map (adj.homEquiv X Y f))
        ((rightComparison adj r).app Y)
    have h₅ : IsIso ((projection C).map (adj.homEquiv X Y f)) ↔
        weakEquivalences C (adj.homEquiv X Y f) :=
      (weakEquivalence_iff_isIso_map_of_isLocalization (projection C) _).symm
    exact h₀.trans (h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅))))

/-- The adjunction `adj` is a Quillen equivalence iff the unit and counit of `chosenAdjunction
adj q r` are both isomorphisms of functors. -/
theorem isQuillenEquivalence_iff_derived_unit_counit :
    adj.IsQuillenEquivalence ↔
      IsIso (chosenAdjunction adj q r).unit ∧ IsIso (chosenAdjunction adj q r).counit :=
  (isQuillenEquivalence_iff_original_words adj q r).trans
    (and_congr (unit_isIso_iff_original_words adj q r).symm
      (counit_isIso_iff_original_words adj q r).symm)

include q in
/-- The adjunction `adj` is a Quillen equivalence iff `right adj r` is an equivalence of
categories. -/
theorem isQuillenEquivalence_iff_derived_right :
    adj.IsQuillenEquivalence ↔ (right adj r).IsEquivalence := by
  constructor
  · intro h
    obtain ⟨hu, hc⟩ := (isQuillenEquivalence_iff_derived_unit_counit adj q r).mp h
    let : IsIso (chosenAdjunction adj q r).unit := hu
    let : IsIso (chosenAdjunction adj q r).counit := hc
    exact (chosenAdjunction adj q r).toEquivalence.isEquivalence_inverse
  · intro h
    let : (right adj r).IsEquivalence := h
    exact (isQuillenEquivalence_iff_derived_unit_counit adj q r).mpr
      ⟨inferInstance, inferInstance⟩

end HomotopicalAlgebra.ChosenReplacementQuillenCriterion
