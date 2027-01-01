/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.AnchoredBox
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for signed splitting of an anchored box -/

open MeasureTheory QuasiMonteCarlo Set

/-- The walk $0,1,1/2,1/2$ subtracts the upper half once and ignores the repeated endpoint. -/
example (ν : AddContent ℝ (supClosure (insert ∅ (unitBoxes 1)))) :
    ν (Set.univ.pi fun _ ↦ Ico 0 (1 / 2)) =
      ν (Set.univ.pi fun _ ↦ Ico 0 1) - ν (Set.univ.pi fun _ ↦ Ico (1 / 2) 1) := by
  let z : Fin 4 → ℝ := ![0, 1, 1 / 2, 1 / 2]
  have h := signed_split ν (fun _ ↦ 2) (fun _ ↦ z) (fun _ ↦ rfl)
    (by intro i k; fin_cases k <;> norm_num [z])
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 3)).symm, Fin.sum_univ_three] at h
  norm_num [Fin.prod_univ_one, Equiv.funUnique, Equiv.piUnique, Fin.last, z, Real.sign,
    min_def, max_def, sub_eq_add_neg] at h ⊢
  exact h

/-- On the unit square the lower corner belongs, but an upper endpoint is excluded. -/
example :
    let S : Set (Fin 2 → ℝ) := Set.univ.pi fun _ ↦ Ico 0 1
    S ∈ unitBoxes 2 ∧ 0 ∈ S ∧ ![0, 1] ∉ S := by
  refine ⟨mem_unitBoxes_iff.mpr ⟨0, 1, by simp, ?_⟩, by simp, ?_⟩
  · ext x
    simp [BoxIntegral.Box.coe_mk']
  · exact fun h ↦ (lt_irrefl (1 : ℝ)) ((mem_univ_pi.mp h 1).2)

/-- The empty product of intervals in dimension zero contains the unique empty tuple. -/
example : (Set.univ : Set (Fin 0 → ℝ)) ∈ unitBoxes 0 := by
  apply mem_unitBoxes_iff.mpr
  refine ⟨0, 0, fun i ↦ Fin.elim0 i, ?_⟩
  ext x
  simp [BoxIntegral.Box.coe_mk']
