/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProjectivePresentationObstruction
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Presentation correction cokernels detect projectivity

If the quotient test object is projective, its actual presentation splits and
the kernel-valued correction map is epic for every target map. Conversely, the
complete presentation obstruction vanishing for all epic target maps gives the
native projective lifting property. Thus the presentation class detects the
extra projectivity that is absent from its general construction.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe v u

namespace CategoryTheory.ShortComplex

open CategoryTheory Limits

variable {D : Type u} [Category.{v} D] [Abelian D]
  (S : ShortComplex D) (hS : S.ShortExact)

include hS in
/-- A projective quotient splits the actual presentation and makes every correction map epic. -/
theorem presentationCorrectionMap_epi_of_projective [Projective S.X₃]
    {U V : D} (B : U ⟶ V) : Epi (S.presentationCorrectionMap B) := by
  let σ := hS.splittingOfProjective
  apply (ModuleCat.epi_iff_surjective _).2
  intro k
  refine ⟨σ.r ≫ k, ?_⟩
  change S.f ≫ (σ.r ≫ k) = k
  rw [← Category.assoc, σ.f_r, Category.id_comp]

include hS in
/-- Every correction-cokernel projection is zero for a projective quotient test object. -/
theorem presentationCorrectionProjection_zero_of_projective [Projective S.X₃]
    {U V : D} (B : U ⟶ V) : cokernel.π (S.presentationCorrectionMap B) = 0 := by
  letI := S.presentationCorrectionMap_epi_of_projective hS B
  apply (cancel_epi (S.presentationCorrectionMap B)).1
  rw [cokernel.condition, comp_zero]

include hS in
/-- The entire correction cokernel is a zero object when the quotient test object is projective. -/
theorem presentationCorrectionCokernel_isZero_of_projective [Projective S.X₃]
    {U V : D} (B : U ⟶ V) : IsZero (cokernel (S.presentationCorrectionMap B)) := by
  apply (IsZero.iff_id_eq_zero _).2
  apply ModuleCat.hom_ext
  ext x
  change x = 0
  have he := (ModuleCat.epi_iff_surjective (cokernel.π (S.presentationCorrectionMap B))).1
    (inferInstance : Epi (cokernel.π (S.presentationCorrectionMap B)))
  obtain ⟨k, hk⟩ := he x
  rw [← hk, S.presentationCorrectionProjection_zero_of_projective hS B]
  rfl

include hS in
/-- A projective quotient has zero complete obstruction for every original stage lift. -/
theorem presentationObstructionClass_zero_of_projective [Projective S.X₃]
    {U V : D} (B : U ⟶ V) (y : S.X₃ ⟶ V) (z : S.X₂ ⟶ U)
    (hz : z ≫ B = S.g ≫ y) : S.presentationObstructionClass B y z hz = 0 := by
  rw [presentationObstructionClass,
    S.presentationCorrectionProjection_zero_of_projective hS B]
  rfl

variable [Projective S.X₂]

include hS in
/-- Vanishing of all complete epic-target obstructions is exactly quotient-object projectivity. -/
theorem projective_iff_all_presentation_epic_obstructions_zero :
    Projective S.X₃ ↔
      ∀ {U V : D} (B : U ⟶ V) [Epi B] (y : S.X₃ ⟶ V)
        (hy : y ≫ cokernel.π B = 0), S.projectivePresentationObstruction B y hy = 0 := by
  constructor
  · intro hp
    letI : Projective S.X₃ := hp
    intro U V B hB y hy
    exact S.presentationObstructionClass_zero_of_projective hS B y
      (S.projectivePresentationStageLift B y hy)
      (S.projectivePresentationStageLift_comp B y hy)
  · intro h
    constructor
    intro X E y B hB
    letI : Epi B := hB
    have hp : cokernel.π B = 0 := by
      apply (cancel_epi B).1
      rw [cokernel.condition, comp_zero]
    have hy : y ≫ cokernel.π B = 0 := by rw [hp, comp_zero]
    exact (S.projectivePresentationObstruction_eq_zero_iff B hS y hy).1 (h B y hy)

include hS in
/-- Zero correction cokernels for all target maps imply the native quotient lifting property. -/
theorem projective_of_all_presentation_cokernels_isZero
    (h : ∀ {U V : D} (B : U ⟶ V), IsZero (cokernel (S.presentationCorrectionMap B))) :
    Projective S.X₃ := by
  apply (S.projective_iff_all_presentation_epic_obstructions_zero hS).2
  intro U V B hB y hy
  have hz := (IsZero.iff_id_eq_zero _).1 (h B)
  have hx := congrArg (fun f => f (S.projectivePresentationObstruction B y hy)) hz
  exact hx

include hS in
/-- A nonprojective quotient forces a nonzero correction class for some epic target. -/
theorem exists_nonzero_presentation_epic_obstruction_of_nonprojective
    (h : ¬ Projective S.X₃) :
    ∃ (U V : D) (B : U ⟶ V) (_ : Epi B) (y : S.X₃ ⟶ V)
      (hy : y ≫ cokernel.π B = 0), S.projectivePresentationObstruction B y hy ≠ 0 := by
  classical
  have hn := mt (S.projective_iff_all_presentation_epic_obstructions_zero hS).2 h
  push_neg at hn
  exact hn

end CategoryTheory.ShortComplex
