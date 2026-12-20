/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PresentationObstructionCoefficientTransport
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

/-!
# Lifting after right-exact coefficient transport

The correction criterion uses only exactness and an epic quotient map; the
presentation inclusion need not be monic. Right-exact coefficients earn these
two conditions from the original short-exact presentation by preserving its
cokernel. Thus a mapped zero obstruction gives a mapped quotient lift even
when nonflat coefficients destroy the original first-map condition.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe vC uC vD uD

namespace CategoryTheory.ShortComplex

open CategoryTheory Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  (S : ShortComplex C) {U V : C} (B : U ⟶ V)

/-- A right-exact presentation gives the same complete zero-class quotient-lift criterion. -/
theorem presentationObstructionClass_lift_iff_of_rightExact (hS : S.Exact) [Epi S.g]
    (y : S.X₃ ⟶ V) (z : S.X₂ ⟶ U) (hz : z ≫ B = S.g ≫ y) :
    S.presentationObstructionClass B y z hz = 0 ↔ ∃ q : S.X₃ ⟶ U, q ≫ B = y := by
  rw [S.presentationObstructionClass_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    let w := z - k ≫ kernel.ι B
    have hw : S.f ≫ w = 0 := by
      dsimp only [w]
      rw [Preadditive.comp_sub, ← Category.assoc, hk,
        S.presentationKernelRestriction_ι, sub_self]
    refine ⟨hS.desc w hw, ?_⟩
    apply (cancel_epi S.g).1
    rw [← Category.assoc, hS.g_desc]
    dsimp only [w]
    rw [Preadditive.sub_comp, Category.assoc, kernel.condition, comp_zero, sub_zero, hz]
  · rintro ⟨q, hq⟩
    let k := kernel.lift B (z - S.g ≫ q) (by
      rw [Preadditive.sub_comp, Category.assoc, hq, hz, sub_self])
    refine ⟨k, ?_⟩
    apply (cancel_mono (kernel.ι B)).1
    rw [Category.assoc, kernel.lift_ι, S.presentationKernelRestriction_ι,
      Preadditive.comp_sub, ← Category.assoc, S.zero, zero_comp, sub_zero]

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F]

/-- Preserving the original presentation cokernel earns mapped exactness. -/
theorem rightExactCoefficientPresentation_exact (hS : S.ShortExact) : (S.map F).Exact :=
  hS.exact.map_of_epi_of_preservesCokernel F hS.epi_g (inferInstance)

/-- Right-exact coefficients retain the epic original quotient map. -/
theorem rightExactCoefficientPresentation_epi (hS : S.ShortExact) : Epi (S.map F).g := by
  letI : Epi S.g := hS.epi_g
  change Epi (F.map S.g)
  infer_instance

/-- The mapped obstruction detects all mapped lifts without requiring a mapped monic inclusion. -/
theorem rightExactCoefficientObstruction_lift_iff (hS : S.ShortExact)
    (y : S.X₃ ⟶ V) (z : S.X₂ ⟶ U) (hz : z ≫ B = S.g ≫ y) :
    (S.map F).presentationObstructionClass (F.map B) (F.map y) (F.map z)
        (by rw [← F.map_comp, hz, F.map_comp]) = 0 ↔
      ∃ q : F.obj S.X₃ ⟶ F.obj U, q ≫ F.map B = F.map y := by
  letI : Epi (S.map F).g := S.rightExactCoefficientPresentation_epi F hS
  exact (S.map F).presentationObstructionClass_lift_iff_of_rightExact (F.map B)
    (S.rightExactCoefficientPresentation_exact F hS) (F.map y) (F.map z)
    (by rw [← F.map_comp, hz, F.map_comp])

/-- Vanishing of the coefficient image is the complete criterion for a mapped quotient lift. -/
theorem rightExactCoefficientImage_lift_iff (hS : S.ShortExact)
    (y : S.X₃ ⟶ V) (z : S.X₂ ⟶ U) (hz : z ≫ B = S.g ≫ y) :
    presentationObstructionCoefficientMap F S B (S.presentationObstructionClass B y z hz) = 0 ↔
      ∃ q : F.obj S.X₃ ⟶ F.obj U, q ≫ F.map B = F.map y := by
  rw [presentationObstructionCoefficientMap_class]
  exact S.rightExactCoefficientObstruction_lift_iff B F hS y z hz

end CategoryTheory.ShortComplex
