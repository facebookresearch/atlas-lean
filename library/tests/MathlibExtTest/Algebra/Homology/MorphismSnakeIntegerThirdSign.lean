/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.CokernelEndomorphismSnake
public import MathlibExtTest.Algebra.Homology.MorphismSnakeIntegerBoundary
public import Mathlib.Data.ZMod.Basic

/-!
# An integral connecting class that distinguishes its negative

The native cokernel row of integer multiplication by three has a positive
connecting map for its actual self-action. A modulo-three cokernel detector sends
the unit connecting class to one and its negative to minus one. These values are
different, so the actual boundary calculation has a nontrivial sign control.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace MathlibExtTest.MorphismSnakeIntegerThirdSign

open MathlibExtTest.MorphismSnakeIntegerBoundary

abbrev modThreeModule : ModuleCat ℤ := ModuleCat.of ℤ (ZMod 3)

def integerTriple : integerModule ⟶ integerModule := (3 : ℤ) • 𝟙 integerModule

/-- Integer multiplication by three has its actual scalar value. -/
lemma integerTriple_apply (x : ℤ) : integerTriple x = 3 * x := by
  simp only [integerTriple, ModuleCat.hom_zsmul, ModuleCat.hom_id,
    LinearMap.zsmul_apply, LinearMap.id_apply, zsmul_eq_mul]

/-- Integer multiplication by three is injective. -/
instance integerTriple_mono : Mono integerTriple := by
  apply (ModuleCat.mono_iff_injective integerTriple).2
  intro x y h
  rw [integerTriple_apply, integerTriple_apply] at h
  omega

/-- Reduction modulo three is the actual linear integer coefficient map. -/
def tripleReduction : integerModule ⟶ modThreeModule :=
  ModuleCat.ofHom ((Int.castAddHom (ZMod 3)).toIntLinearMap)

/-- Reduction kills the defining integer triple map. -/
theorem tripleReduction_condition : integerTriple ≫ tripleReduction = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (((3 : ℤ) * x : ℤ) : ZMod 3) = 0
  simp

/-- The modulo-three readout is constructed by the native cokernel descent. -/
def tripleDetector : cokernel integerTriple ⟶ modThreeModule :=
  cokernel.desc integerTriple tripleReduction tripleReduction_condition

abbrev tripleProjection : integerModule ⟶ cokernel integerTriple :=
  cokernel.π integerTriple

/-- The actual cokernel detector retains every integer representative. -/
theorem tripleDetector_projection (x : ℤ) :
    tripleDetector (tripleProjection x) = (x : ZMod 3) := by
  exact congrArg (fun a : integerModule ⟶ modThreeModule => a x)
    (cokernel.π_desc integerTriple tripleReduction tripleReduction_condition)

abbrev tripleKernelLift : integerModule ⟶ kernel ((cokernelSelfSnakeMorphism integerTriple).τ₃) :=
  cokernelSelfSnakeLift integerTriple

abbrev tripleBoundary : kernel ((cokernelSelfSnakeMorphism integerTriple).τ₃) ⟶
    cokernel integerTriple := cokernelSelfSnakeBoundary integerTriple

/-- The actual compatible unit lifts give the positive unit cokernel class. -/
theorem tripleBoundary_unit :
    tripleBoundary (tripleKernelLift (1 : ℤ)) = tripleProjection (1 : ℤ) :=
  congrArg (fun a : integerModule ⟶ cokernel integerTriple => a (1 : ℤ))
    (cokernelSelfSnakeLift_boundary integerTriple)

/-- The positive connecting class has the actual modulo-three value one. -/
theorem tripleBoundary_readout :
    tripleDetector (tripleBoundary (tripleKernelLift (1 : ℤ))) = (1 : ZMod 3) := by
  rw [tripleBoundary_unit, tripleDetector_projection]

/-- The chosen connecting class is nonzero. -/
theorem tripleBoundary_unit_ne_zero : tripleBoundary (tripleKernelLift (1 : ℤ)) ≠ 0 := by
  intro h
  have hr := tripleBoundary_readout
  rw [h, map_zero] at hr
  exact (by decide : (0 : ZMod 3) ≠ 1) hr

/-- The chosen input kernel point is nonzero. -/
theorem tripleKernelLift_unit_ne_zero : tripleKernelLift (1 : ℤ) ≠ 0 := by
  intro h
  apply tripleBoundary_unit_ne_zero
  rw [h, map_zero]

/-- The negative unit class has a different actual detector value. -/
theorem tripleDetector_negative_unit :
    tripleDetector (-(tripleProjection (1 : ℤ))) = (-1 : ZMod 3) := by
  rw [map_neg, tripleDetector_projection]

/-- Reversing the actual connecting sign gives the wrong unit class. -/
theorem tripleBoundary_wrong_negative :
    tripleBoundary (tripleKernelLift (1 : ℤ)) ≠ -(tripleProjection (1 : ℤ)) := by
  intro h
  have hp := tripleBoundary_readout
  rw [h, tripleDetector_negative_unit] at hp
  exact (by decide : (-1 : ZMod 3) ≠ 1) hp

/-- The connecting map is invertible by the generic cokernel-row construction. -/
instance tripleBoundary_isIso : IsIso tripleBoundary :=
  cokernelSelfSnakeBoundary_isIso integerTriple

end MathlibExtTest.MorphismSnakeIntegerThirdSign
