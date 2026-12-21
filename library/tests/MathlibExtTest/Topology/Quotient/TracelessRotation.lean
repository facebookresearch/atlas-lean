/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Quotient.TracelessRotation.Regular
import MathlibExt.Topology.Quotient.TracelessRotation.Invariants
import Mathlib.Tactic

/-!
# Both walls, their common endpoint, and the four interior rotations
-/

noncomputable section
open Matrix Set Function Topology NNReal Topology.TracelessRotation
open scoped Topology.TracelessRotation
namespace TracelessRotationTest

local notation "G" => specialOrthogonalGroup (Fin 3) ℝ
-- The traceless symmetric real `3 × 3` matrices, as a set of matrices.
local notation "space" =>
  (MathlibExt.Analysis.PDE.EulerReynolds.symmetricTraceFree 3 : Set (Matrix (Fin 3) (Fin 3) ℝ))
local notation "O₂" => orthogonalGroup (Fin 2) ℝ
local notation "C₂" => Multiplicative (ZMod 2)

example : levels (1,1) = ![1,0,-1] := by funext i; fin_cases i <;> norm_num [levels]
example : levels (0,3) = ![1,1,-2] := by funext i; fin_cases i <;> norm_num [levels]
example : levels (3,0) = ![2,-1,-1] := by funext i; fin_cases i <;> norm_num [levels]
example (g : ℝ≥0 × ℝ≥0) : quadrant (orbitSection g) = g := quadrant_read _
example : MulAction.stabilizer G (sectionMatrix (0,0)) = ⊤ := apex
example : Nonempty (ContinuousMulEquiv O₂ (MulAction.stabilizer G (sectionMatrix (0,3)))) :=
  open_walls (Or.inl ⟨rfl,by norm_num⟩)
example : Nonempty (ContinuousMulEquiv O₂ (MulAction.stabilizer G (sectionMatrix (3,0)))) :=
  open_walls (Or.inr ⟨by norm_num,rfl⟩)
example : Nonempty ((C₂ × C₂) ≃* MulAction.stabilizer G (sectionMatrix (1,1))) :=
  ⟨klein_chart _ (by norm_num) (by norm_num)⟩
example : (sectionMatrix (1,1)).val.det = 0 := by
  simp [sectionMatrix,det_diagonal,Fin.prod_univ_three,levels]
example (A B : space) : A ∈ MulAction.orbit G B ↔
    powerSum A = powerSum B ∧ A.val.det = B.val.det := marked_orbit A B
example (R : G) (A : space) : (orbit_chart A (R : G ⧸ _)).val = R • A := orbit_read A R
example (U : O₂) (e : Equiv.Perm (Fin 3)) : plane ((insertPlane e U).val.submatrix e e) = U.val :=
  extract_insert e U
example (A : space) (R : G) : quadrant (Quotient.mk _ (R • A)) = quadrant (Quotient.mk _ A) := by
  exact congrArg quadrant (Quotient.sound (show R • A ∈ MulAction.orbit G A from ⟨R,rfl⟩))
example : 4*(powerSum (sectionMatrix (1,1)))^3 - 27*(sectionMatrix (1,1)).val.det^2 = 4 := by
  have e := (discriminant (sectionMatrix (1,1))).1
  have k : quadrant (Quotient.mk _ (sectionMatrix (1,1))) = (1,1) := quadrant_read _
  rw [k] at e; norm_num at e; exact e
example (u : ℝ≥0 × ℝ≥0) : (4*(powerSum (sectionMatrix u))^3 - 27*(sectionMatrix u).val.det^2 = 0) ↔
    u.1 = 0 ∨ u.2 = 0 := by
  have e := (discriminant (sectionMatrix u)).2
  rwa [show quadrant (Quotient.mk _ (sectionMatrix u)) = u from quadrant_read _] at e

example (u : ℝ≥0 × ℝ≥0) (e : Equiv.Perm (Fin 3)) (h : levels u (e 0) = levels u (e 1))
    (k : levels u (e 0) ≠ levels u (e 2)) (U : O₂) :
    (wall_chart u e h k U).val.val (e 2) (e 2) = U.val.det := by
  rw [wall_chart_apply]; change (block _ _).submatrix e.symm e.symm (e 2) (e 2) = _
  simp only [Matrix.submatrix_apply,Equiv.symm_apply_apply]; rfl
example (u : ℝ≥0 × ℝ≥0) (e : Equiv.Perm (Fin 3)) (h : levels u (e 0) = levels u (e 1))
    (k : levels u (e 0) ≠ levels u (e 2)) (R : MulAction.stabilizer G (sectionMatrix u)) :
    ((wall_chart u e h k).symm R).val = plane (R.val.val.submatrix e e) := wall_chart_symm_apply ..
example (p : C₂ × C₂) : (klein_chart (1,1) (by norm_num) (by norm_num) p).val.val 0 0 =
    if p.1.toAdd = 0 then 1 else -1 := by rw [klein_chart_apply]; simp [signs]

end TracelessRotationTest
