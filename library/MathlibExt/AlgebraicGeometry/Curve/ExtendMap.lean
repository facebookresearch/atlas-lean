/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-!
# Extension of morphisms from the generic point of a regular curve

Over a separated base scheme, a morphism from the generic point of an integral scheme whose local
rings are valuation rings to a proper scheme extends to the whole scheme
(`exists_fromSpecStalk_comp_eq`).
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

variable {C X S : Scheme.{u}} [IsIntegral C]

-- A morphism from the generic point to a proper scheme extends to the spectrum of a local ring that
-- is a valuation ring.
private lemma exists_specMap_comp_eq_of_valuationRing (c : C ⟶ S) (f : X ⟶ S) [IsProper f]
    (φ : Spec C.functionField ⟶ X) (hφ : φ ≫ f = C.fromSpecStalk (genericPoint C) ≫ c) (x : C)
    [ValuationRing (C.presheaf.stalk x)] :
    ∃ l : Spec (C.presheaf.stalk x) ⟶ X,
      Spec.map (C.presheaf.stalkSpecializes ((genericPoint_spec C).specializes trivial)) ≫ l = φ ∧
      l ≫ f = C.fromSpecStalk x ≫ c := by
  have hval : ValuativeCriterion.Existence f := by
    have : UniversallyClosed f := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at this
    exact this.1
  have hsq : CommSq φ (Spec.map (CommRingCat.ofHom (algebraMap (C.presheaf.stalk x)
      C.functionField))) f (C.fromSpecStalk x ≫ c) := by
    refine ⟨hφ.trans ?_⟩
    rw [← Category.assoc]
    congr 1
    exact (Scheme.SpecMap_stalkSpecializes_fromSpecStalk
      ((genericPoint_spec C).specializes trivial)).symm
  obtain ⟨⟨l, hl₁, hl₂⟩⟩ := (hval ⟨C.presheaf.stalk x, C.functionField, φ, _, hsq⟩).exists_lift
  exact ⟨l, hl₁, hl₂⟩

omit [IsIntegral C] in
private lemma specMap_stalkSpecializes_comp_fromSpecStalkOfMem (U : C.Opens) {x y : C} (h : x ⤳ y)
    (hx : x ∈ U) (hy : y ∈ U) :
    Spec.map (C.presheaf.stalkSpecializes h) ≫ U.fromSpecStalkOfMem y hy =
      U.fromSpecStalkOfMem x hx := by
  rw [← cancel_mono U.ι, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
    Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]

/-- **Extension of morphisms from curves.** Let `S` be a separated scheme, `X` a proper scheme over
`S`, and `C` an integral scheme over `S` whose local rings are valuation rings. Every morphism over
`S` from the spectrum of the function field of `C` to `X` extends to a morphism over `S` from `C` to
`X`. -/
theorem exists_fromSpecStalk_comp_eq [S.IsSeparated] (c : C ⟶ S) (f : X ⟶ S) [IsProper f]
    [∀ x : C, ValuationRing (C.presheaf.stalk x)] (φ : Spec C.functionField ⟶ X)
    (hφ : φ ≫ f = C.fromSpecStalk (genericPoint C) ≫ c) :
    ∃ h : C ⟶ X, C.fromSpecStalk (genericPoint C) ≫ h = φ ∧ h ≫ f = c := by
  have : X.IsSeparated := ⟨by
    rw [← terminal.comp_from f]
    infer_instance⟩
  let r : C ⤏ X := Scheme.RationalMap.ofFunctionField c f φ hφ
  have hr : r.fromFunctionField = φ := Scheme.RationalMap.fromFunctionField_ofFunctionField c f φ hφ
  have hdom : r.toPartialMap.domain = ⊤ := by
    refine top_le_iff.1 fun x _ ↦ ?_
    obtain ⟨l, hl₁, hl₂⟩ := exists_specMap_comp_eq_of_valuationRing c f φ hφ x
    refine Scheme.RationalMap.mem_domain.2 ⟨Scheme.PartialMap.ofFromSpecStalk c f l hl₂,
      Scheme.PartialMap.mem_domain_ofFromSpecStalk c f l hl₂, ?_⟩
    apply Scheme.RationalMap.eq_of_fromFunctionField_eq
    rw [hr, ← hl₁]
    have hη : genericPoint C ∈ (Scheme.PartialMap.ofFromSpecStalk c f l hl₂).domain :=
      ((genericPoint_spec C).specializes trivial).mem_open
        (Scheme.PartialMap.ofFromSpecStalk c f l hl₂).domain.2
        (Scheme.PartialMap.mem_domain_ofFromSpecStalk c f l hl₂)
    have h₁ : (Scheme.PartialMap.ofFromSpecStalk c f l hl₂).fromSpecStalkOfMem
        (Scheme.PartialMap.mem_domain_ofFromSpecStalk c f l hl₂) = l :=
      Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk c f l hl₂
    conv_rhs => rw [← h₁]
    rw [Scheme.PartialMap.fromSpecStalkOfMem, ← Category.assoc,
      specMap_stalkSpecializes_comp_fromSpecStalkOfMem _ _ hη]
    rfl
  let i : C ⟶ r.toPartialMap.domain := C.topIso.inv ≫ (C.isoOfEq hdom).inv
  have hi : i ≫ r.toPartialMap.domain.ι = 𝟙 C := by
    simp [i]
  have h₁ : C.fromSpecStalk (genericPoint C) ≫ i ≫ r.toPartialMap.hom = φ := by
    have hη : genericPoint C ∈ r.toPartialMap.domain := by rw [hdom]; trivial
    have h₂ : C.fromSpecStalk (genericPoint C) ≫ i =
        r.toPartialMap.domain.fromSpecStalkOfMem _ hη := by
      rw [← cancel_mono r.toPartialMap.domain.ι, Category.assoc, hi, Category.comp_id,
        Scheme.Opens.fromSpecStalkOfMem_ι]
    rw [← Category.assoc, h₂]
    refine Eq.trans ?_ hr
    conv_rhs => rw [← r.toRationalMap_toPartialMap]
    rfl
  refine ⟨i ≫ r.toPartialMap.hom, h₁, ?_⟩
  have : IsDominant (C.fromSpecStalk (genericPoint C)) := by
    refine ⟨fun y ↦ ?_⟩
    refine closure_mono ?_ ((genericPoint_spec C).specializes (Set.mem_univ y)).mem_closure
    rintro _ rfl
    exact ⟨_, Scheme.fromSpecStalk_closedPoint⟩
  refine ext_of_isDominant_of_isSeparated (terminal.from S) (Subsingleton.elim _ _)
    (C.fromSpecStalk (genericPoint C)) ?_
  rw [← Category.assoc, h₁, hφ]

end AlgebraicGeometry
