/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CyclicCompressionCoefficient
public import MathlibExtTest.Algebra.Homology.ShortComplex.CyclicCompressionZModFourTests

/-!
# A noninvertible coefficient on the torsion cyclic compression

The coefficient transformation twice the identity of the integer-module
forgetful functor acts on the original ZMod 4 cyclic triple. Its middle map
sends one to two, while both compressed endpoint maps are zero.

The canonical coefficient square uses the original compression comparison.
The nonzero quotient class of the earlier client detects that this coefficient
map is not invertible. No invertibility of the coefficient is supplied.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
open MathlibExtTest.CyclicCompressionFunctor

namespace MathlibExtTest.CyclicCompressionCoefficient

local instance : U.Additive := inferInstance
local instance : PreservesFiniteLimits U := by
  have : U.IsRightAdjoint := U.asEquivalence.symm.toAdjunction.isRightAdjoint
  infer_instance
local instance : PreservesFiniteColimits U := by
  have : U.IsLeftAdjoint := U.asEquivalence.toAdjunction.isLeftAdjoint
  infer_instance

def doubling : U ⟶ U := (2 : ℕ) • 𝟙 U
def doubledMap : T ⟶ T :=
  CyclicCompression.coefficientMap U U two two two two_sq two_sq two_sq doubling

theorem doubling_component : doubling.app M = U.map two := by
  change (2 : ℕ) • 𝟙 (U.obj M) = U.map ((2 : ℕ) • 𝟙 M)
  simp only [Functor.map_nsmul]
  exact congrArg (fun f : U.obj M ⟶ U.obj M => (2 : ℕ) • f) (U.map_id M).symm

/-- The square is the actual generic coefficient comparison with doubling. -/
theorem comparison_square :
    S.mapNatTrans doubling ≫ comparison.hom = comparison.hom ≫ doubledMap :=
  CyclicCompression.comparison_coefficient_square U U two two two
    two_sq two_sq two_sq doubling

theorem doubledMap_middle : doubledMap.τ₂ = U.map two := by
  change doubling.app M = U.map two
  exact doubling_component

theorem doubledMap_middle_one : doubledMap.τ₂ (1 : ZMod 4) = (2 : ZMod 4) := by
  rw [doubledMap_middle]
  change two (1 : ZMod 4) = 2
  rw [two_apply, mul_one]

theorem doubledMap_middle_two : doubledMap.τ₂ (2 : ZMod 4) = 0 := by
  rw [doubledMap_middle]
  change two (2 : ZMod 4) = (0 : ZMod 4)
  exact Eq.trans (two_apply (2 : ZMod 4)) (by decide : (2 : ZMod 4) * 2 = 0)

/-- The original cokernel projection makes the left coefficient map zero. -/
theorem doubledMap_left_zero : doubledMap.τ₁ = 0 := by
  apply (cancel_epi (cokernel.π (U.map two))).1
  change cokernel.π (U.map two) ≫
    (CyclicCompression.coefficientMap U U two two two two_sq two_sq two_sq doubling).τ₁ =
      cokernel.π (U.map two) ≫ 0
  rw [CyclicCompression.coefficientMap_π, doubling_component, cokernel.condition, comp_zero]

/-- The original kernel inclusion makes the right coefficient map zero. -/
theorem doubledMap_right_zero : doubledMap.τ₃ = 0 := by
  apply (cancel_mono (kernel.ι (U.map two))).1
  change (CyclicCompression.coefficientMap U U two two two two_sq two_sq two_sq doubling).τ₃ ≫
      kernel.ι (U.map two) = 0 ≫ kernel.ι (U.map two)
  rw [CyclicCompression.coefficientMap_ι, doubling_component, kernel.condition, zero_comp]

theorem doubledMap_kills_original_class : doubledMap.τ₁ targetClass = 0 := by
  rw [doubledMap_left_zero]
  rfl

/-- The original nonzero quotient class refutes invertibility of this map. -/
theorem doubledMap_not_isIso : ¬ IsIso doubledMap := by
  intro h
  have : IsIso doubledMap := h
  have : IsIso doubledMap.τ₁ := inferInstance
  let e := asIso doubledMap.τ₁
  have he := congrArg (fun f : T.X₁ ⟶ T.X₁ => f targetClass) e.hom_inv_id
  change e.inv (doubledMap.τ₁ targetClass) = targetClass at he
  rw [doubledMap_kills_original_class, map_zero] at he
  exact targetClass_ne_zero he.symm

example : doubledMap.τ₂ (1 : ZMod 4) ≠ 0 := by
  intro h
  have h20 : (2 : ZMod 4) = 0 := Eq.trans (Eq.symm doubledMap_middle_one) h
  exact (by decide : (2 : ZMod 4) ≠ 0) h20

example : doubledMap.τ₂ (1 : ZMod 4) ≠ (1 : ZMod 4) := by
  intro h
  have h21 : (2 : ZMod 4) = 1 := Eq.trans (Eq.symm doubledMap_middle_one) h
  exact (by decide : (2 : ZMod 4) ≠ 1) h21
example : doubledMap.τ₂ (2 : ZMod 4) = 0 := doubledMap_middle_two
example : doubledMap.τ₁ targetClass = 0 := doubledMap_kills_original_class
example : doubledMap.τ₃ targetRightClass = 0 := by rw [doubledMap_right_zero]; rfl
example : ¬ IsIso doubledMap := doubledMap_not_isIso

end MathlibExtTest.CyclicCompressionCoefficient
