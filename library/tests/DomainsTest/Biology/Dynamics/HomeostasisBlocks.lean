/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.HomeostasisBlocks
import Domains.Biology.Dynamics.InfinitesimalHomeostasis
import MathlibExt.LinearAlgebra.Matrix.HurwitzBlockTriangular
import Mathlib.Tactic.FinCases

/-!
# Self-couplings and signs in the structural determinant

The regulator feeds back to the input, and the input drives the regulator and the output.
If the regulator's self-coupling is forbidden, the homeostasis matrix has a zero column,
although the network is core and its displayed Jacobian is linearly stable.
-/

open InputOutputNetwork Matrix Relation MetaMathlibExt.Matrix

/-- The regulating feedback loop has trace `−2`, determinant one; the output relaxes at rate one.

Sources: original example testing the pattern hypothesis in §2.1 of Lin, Antoneli and Wang. -/
private def J : Matrix (Fin 3) (Fin 3) ℝ := !![-2, -1, 0; 1, 0, 0; 1, 0, -1]

/-- The arrows go from columns to rows of the displayed Jacobian's nonzero entries.

Sources: Wang, Huang, Antoneli and Golubitsky, §1.2, assumption (b). -/
private abbrev edge (i j : Fin 3) : Prop := J j i ≠ 0

private theorem core (j : Fin 3) : ReflTransGen edge 0 j ∧ ReflTransGen edge j 2 := by
  have h₀₁ : edge 0 1 := by norm_num [edge, J]
  have h₁₀ : edge 1 0 := by norm_num [edge, J]
  have h₀₂ : edge 0 2 := by norm_num [edge, J]
  fin_cases j
  · exact ⟨.refl, .single h₀₂⟩
  · exact ⟨.single h₀₁, (ReflTransGen.single h₁₀).tail h₀₂⟩
  · exact ⟨.single h₀₂, .refl⟩

example : J.IsHurwitz ∧ (∀ j, ReflTransGen edge 0 j ∧ ReflTransGen edge j 2) ∧
    (patternMatrix (fun i j : Fin 2 ↦ edge j.castSucc i.succ)).det = 0 := by
  refine ⟨Matrix.isHurwitz_of_col_two_eq_zero J rfl rfl (by norm_num [J])
    (by norm_num [J]) (by norm_num [J]), core, ?_⟩
  apply Matrix.det_eq_zero_of_column_eq_zero 1
  intro i
  fin_cases i <;> norm_num [patternMatrix, edge, J]

example : (patternMatrix (fun i j : Fin 2 ↦ j.castSucc = i.succ ∨ edge j.castSucc i.succ)).det ≠
    0 := by
  apply core_homeostasis_det_ne_zero (fun i j ↦ i = j ∨ edge i j) (fun _ _ _ ↦ Or.inl rfl)
  exact ReflTransGen.mono (fun _ _ h ↦ Or.inr h) _ _ (core 2).1

example (a b c : ℝ) :
    (homeostasisMatrix (n := 1) !![0, 0, 0; a, b, 0; c, 0, 0]).det = -(b * c) := by
  simp [homeostasisMatrix, Matrix.det_fin_two]

example : (blockSubnetwork (id : Fin 2 → Fin 2) id (· ≤ ·) (fun _ ↦ ()) ()).2 1 0 ∧
    ¬(blockSubnetwork (id : Fin 2 → Fin 2) id (· ≤ ·) (fun _ ↦ ()) ()).2 0 0 := by
  simp [blockSubnetwork]
