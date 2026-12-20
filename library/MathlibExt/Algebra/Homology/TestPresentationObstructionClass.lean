/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.TestPresentationKernelLiftCriterion
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The cokernel obstruction to descending a presentation-stage lift

Precomposition with the first presentation map gives a native linear map between
kernel-valued Hom modules. Its cokernel records the restriction of a lift on the
middle object. The class is independent of the middle-object lift and vanishes
exactly when that lift can be corrected to descend to the quotient object.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe v u

namespace CategoryTheory.ShortComplex

open CategoryTheory Limits

variable {D : Type u} [Category.{v} D] [Abelian D]
  (S : ShortComplex D) {U V : D} (B : U ⟶ V)

/-- Native linear Yoneda restricts kernel-valued maps along the presentation inclusion. -/
def presentationCorrectionMap :
    ModuleCat.of ℤ (S.X₂ ⟶ kernel B) ⟶ ModuleCat.of ℤ (S.X₁ ⟶ kernel B) :=
  ((linearYoneda ℤ D).obj (kernel B)).map S.f.op

/-- The correction map keeps the original inclusion on every kernel-valued representative. -/
@[simp]
theorem presentationCorrectionMap_apply (k : S.X₂ ⟶ kernel B) :
    S.presentationCorrectionMap B k = S.f ≫ k := rfl

/-- The original lift restriction determines its class in the native correction cokernel. -/
def presentationObstructionClass (y : S.X₃ ⟶ V) (z : S.X₂ ⟶ U)
    (hz : z ≫ B = S.g ≫ y) : cokernel (S.presentationCorrectionMap B) :=
  (cokernel.π (S.presentationCorrectionMap B))
    (S.presentationKernelRestriction B y z hz)

/-- The class vanishes exactly when its restriction is the image of a kernel correction. -/
theorem presentationObstructionClass_eq_zero_iff (y : S.X₃ ⟶ V)
    (z : S.X₂ ⟶ U) (hz : z ≫ B = S.g ≫ y) :
    S.presentationObstructionClass B y z hz = 0 ↔
      ∃ k : S.X₂ ⟶ kernel B, S.f ≫ k = S.presentationKernelRestriction B y z hz := by
  let r := S.presentationCorrectionMap B
  let d := S.presentationKernelRestriction B y z hz
  have he := (cokernelSequence_exact r).moduleCat_range_eq_ker
  change LinearMap.range r.hom = LinearMap.ker (cokernel.π r).hom at he
  change (cokernel.π r) d = 0 ↔ ∃ k, r k = d
  constructor
  · intro hd
    have hm : d ∈ LinearMap.range r.hom := by
      rw [he]
      exact hd
    exact hm
  · rintro ⟨k, rfl⟩
    change (r ≫ cokernel.π r) k = 0
    rw [cokernel.condition]
    rfl

/-- For an actual short-exact presentation, zero obstruction is precisely quotient liftability. -/
theorem presentationObstructionClass_lift_iff (hS : S.ShortExact)
    (y : S.X₃ ⟶ V) (z : S.X₂ ⟶ U) (hz : z ≫ B = S.g ≫ y) :
    S.presentationObstructionClass B y z hz = 0 ↔ ∃ q : S.X₃ ⟶ U, q ≫ B = y := by
  rw [S.presentationObstructionClass_eq_zero_iff]
  exact (S.presentation_lift_iff_kernel_correction B hS y z hz).symm

/-- Different middle-object lifts of the same map produce the same complete cokernel class. -/
theorem presentationObstructionClass_eq_of_stage_lifts (y : S.X₃ ⟶ V)
    (z z' : S.X₂ ⟶ U) (hz : z ≫ B = S.g ≫ y) (hz' : z' ≫ B = S.g ≫ y) :
    S.presentationObstructionClass B y z hz =
      S.presentationObstructionClass B y z' hz' := by
  apply sub_eq_zero.mp
  change (cokernel.π (S.presentationCorrectionMap B))
      (S.presentationKernelRestriction B y z hz) -
    (cokernel.π (S.presentationCorrectionMap B))
      (S.presentationKernelRestriction B y z' hz') = 0
  rw [← map_sub, S.presentationKernelRestriction_difference]
  change (S.presentationCorrectionMap B ≫ cokernel.π (S.presentationCorrectionMap B))
    (S.presentationLiftDifference B y z z' hz hz') = 0
  rw [cokernel.condition]
  rfl

/-- The restriction of the zero stage lift is the zero kernel map. -/
@[simp]
theorem presentationKernelRestriction_zero :
    S.presentationKernelRestriction B 0 0 (by simp) = 0 := by
  apply (cancel_mono (kernel.ι B)).1
  rw [S.presentationKernelRestriction_ι, comp_zero, zero_comp]

/-- Addition of actual stage lifts adds their kernel-valued restrictions. -/
theorem presentationKernelRestriction_add (y y' : S.X₃ ⟶ V)
    (z z' : S.X₂ ⟶ U) (hz : z ≫ B = S.g ≫ y) (hz' : z' ≫ B = S.g ≫ y') :
    S.presentationKernelRestriction B (y + y') (z + z')
        (by rw [Preadditive.add_comp, hz, hz', Preadditive.comp_add]) =
      S.presentationKernelRestriction B y z hz + S.presentationKernelRestriction B y' z' hz' := by
  apply (cancel_mono (kernel.ι B)).1
  rw [S.presentationKernelRestriction_ι, Preadditive.add_comp,
    S.presentationKernelRestriction_ι, S.presentationKernelRestriction_ι,
    Preadditive.comp_add]

/-- Zero representatives have zero obstruction class. -/
@[simp]
theorem presentationObstructionClass_zero :
    S.presentationObstructionClass B 0 0 (by simp) = 0 := by
  simp only [presentationObstructionClass, S.presentationKernelRestriction_zero, map_zero]

/-- The native correction cokernel adds the classes of actual stage lifts. -/
theorem presentationObstructionClass_add (y y' : S.X₃ ⟶ V)
    (z z' : S.X₂ ⟶ U) (hz : z ≫ B = S.g ≫ y) (hz' : z' ≫ B = S.g ≫ y') :
    S.presentationObstructionClass B (y + y') (z + z')
        (by rw [Preadditive.add_comp, hz, hz', Preadditive.comp_add]) =
      S.presentationObstructionClass B y z hz + S.presentationObstructionClass B y' z' hz' := by
  simp only [presentationObstructionClass, S.presentationKernelRestriction_add, map_add]

end CategoryTheory.ShortComplex
