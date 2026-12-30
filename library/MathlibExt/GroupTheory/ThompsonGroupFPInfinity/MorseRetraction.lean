/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.MorseCoordinates

/-!
# The algebraic retraction onto critical coordinates

Remove lower coordinates by a boundary of an upper chain, then read off the
critical part. In the opposite direction correct the boundary of a critical
chain by an upper chain. The two composites are respectively the identity and
the identity minus the two adjacent boundary-homotopy composites.
-/

@[expose] public section

noncomputable section

namespace ThompsonCubical.Morse

open ThompsonPL

/-- Clear the lower coordinates without changing the homology class of a cycle. -/
def clearLower (n : ℕ) : Chains n →ₗ[GroupRing] Chains n :=
  LinearMap.id - (boundary n).comp (contraction n)

/-- The identity in degree zero and `id - h ∂` in positive degrees. This map kills chains
supported entirely on upper cells; it need not remove every upper coefficient of a general chain. -/
def clearUpper : (n : ℕ) → Chains n →ₗ[GroupRing] Chains n
  | 0 => LinearMap.id
  | n + 1 => LinearMap.id - (contraction n).comp (boundary n)

/-- Project to the critical coordinates after lower-coordinate elimination. -/
def project (n : ℕ) : Chains n →ₗ[GroupRing] Reduced n := (coreOut n).comp (clearLower n)

/-- Include critical coordinates and correct their upper part. -/
def liftCore (n : ℕ) : Reduced n →ₗ[GroupRing] Chains n := (clearUpper n).comp (coreIn n)

private theorem clearLower_apply {n : ℕ} (x : Chains n) :
    clearLower n x = x - boundary n (contraction n x) := rfl

private theorem clearUpper_succ {n : ℕ} (x : Chains (n + 1)) :
    clearUpper (n + 1) x = x - contraction n (boundary n x) := rfl

private theorem cleared {n : ℕ} (x : Chains n) : lowerOut n (clearLower n x) = 0 := by
  rw [clearLower_apply, map_sub, lower_boundary_contraction, sub_self]

private theorem contraction_of_zero {n : ℕ} {x : Chains n} (h : lowerOut n x = 0) :
    contraction n x = 0 := by
  simp only [contraction, liftLower, LinearMap.comp_apply, h, map_zero]

private theorem project_coreIn {n : ℕ} (x : Reduced n) : project n (coreIn n x) = x := by
  change coreOut n (clearLower n (coreIn n x)) = _
  rw [clearLower_apply, contraction_of_zero (lower_coreIn x), map_zero, sub_zero, coreOut_in]

private theorem project_upper {n : ℕ} (a : Pair n →₀ GroupRing) :
    project (n + 1) (upperIn n a) = 0 := by
  change coreOut _ (clearLower _ (upperIn n a)) = 0
  rw [clearLower_apply, contraction_of_zero (lower_upperIn a), map_zero, sub_zero, core_upperIn]

/-- Projecting a lifted critical chain gives back all its coordinates. -/
theorem project_liftCore (n : ℕ) (x : Reduced n) : project n (liftCore n x) = x := by
  cases n with
  | zero => exact project_coreIn x
  | succ n =>
    change project _ (coreIn _ x - upperIn n _) = x
    rw [map_sub, project_upper, sub_zero, project_coreIn]

private theorem clearUpper_decompose {n : ℕ} (x : Chains n) (hL : lowerOut n x = 0) :
    clearUpper n (coreIn n (coreOut n x)) = clearUpper n x := by
  let z := x - coreIn n (coreOut n x)
  have hK : coreOut n z = 0 := by rw [show z = _ from rfl, map_sub, coreOut_in, sub_self]
  have hZ : lowerOut n z = 0 := by rw [show z = _ from rfl, map_sub, lower_coreIn, hL, sub_zero]
  suffices he : clearUpper n z = 0 by
    change clearUpper n (x - _) = 0 at he
    rw [map_sub, sub_eq_zero] at he
    exact he.symm
  cases n with
  | zero => exact coreOut_zero_injective (hK.trans (map_zero _).symm)
  | succ n =>
    obtain ⟨a, ha⟩ := upper_supported z hZ hK
    rw [← ha, clearUpper_succ, contraction_boundary_upper, sub_self]

/-- Lift after projection is upper and lower elimination on the original chain. -/
theorem liftCore_project (n : ℕ) (x : Chains n) :
    liftCore n (project n x) = clearUpper n (clearLower n x) :=
  clearUpper_decompose _ (cleared x)

/-- The degree-zero retraction differs from the identity by a boundary. -/
theorem retract_zero (x : Chains 0) :
    liftCore 0 (project 0 x) = x - boundary 0 (contraction 0 x) := liftCore_project 0 x

/-- The retraction differs from the identity by `d h + h d` in every positive degree. -/
theorem retract_succ {n : ℕ} (x : Chains (n + 1)) : liftCore (n + 1) (project (n + 1) x) =
    x - boundary (n + 1) (contraction (n + 1) x) - contraction n (boundary n x) := by
  rw [liftCore_project, clearUpper_succ, clearLower_apply, map_sub]
  have h : boundary n (boundary (n + 1) (contraction (n + 1) x)) = 0 :=
    DFunLike.congr_fun (boundary_squared n) _
  rw [h, sub_zero]

end ThompsonCubical.Morse
