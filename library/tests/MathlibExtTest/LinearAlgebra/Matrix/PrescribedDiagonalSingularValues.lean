/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PrescribedDiagonalSingularValues
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix Finset

namespace MathlibExtTest.LinearAlgebra.Matrix.PrescribedDiagonalSingularValues

private abbrev Realized {N : ℕ} (s : Fin N → ℝ) (d : Fin N → ℂ) :=
  ∃ U V : unitaryGroup (Fin N) ℂ, (U.val * diagonal (fun i ↦ (s i : ℂ)) * V.valᴴ).diag = d

-- All prefix tests pass, but the signed final test rules out (1,0) as a unitary diagonal.
example : (∀ p : Fin 2, ∑ i ∈ Iic p, ‖(![1, 0] i : ℂ)‖ ≤ ∑ _ ∈ Iic p, (1 : ℝ)) ∧
    ¬ Realized (fun _ : Fin 2 ↦ 1) ![1, 0] := by
  let d : Fin 2 → ℂ := ![1, 0]
  have hx : Antitone (fun i ↦ ‖d i‖) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> norm_num [d] at *
  have sort : (fun i ↦ ‖d i‖) ∘ Tuple.sortDesc (fun i ↦ ‖d i‖) = fun i ↦ ‖d i‖ :=
    (Tuple.comp_sort_eq_comp_iff_monotone (f := OrderDual.toDual ∘ (fun i ↦ ‖d i‖))
      (σ := Equiv.refl _)).2 hx |>.symm
  refine ⟨fun p ↦ sum_le_sum fun i _ ↦ ?_, ?_⟩
  · fin_cases i <;> norm_num
  · intro h
    have ht := ((exists_diagonal_with_singularValues_iff (n := 1) (fun _ ↦ 1) antitone_const
      (fun _ ↦ zero_le_one) d).mp h).2
    change ∑ i, ((fun i ↦ ‖d i‖) ∘ Tuple.sortDesc (fun i ↦ ‖d i‖)) i - 2 * _ ≤ _ at ht
    rw [sort] at ht; norm_num [Fin.sum_univ_two, d, Fin.last] at ht

-- A rank-deficient, repeated singular spectrum, with a nonreal diagonal not in modulus order.
example : Realized (![1, 1, 0] : Fin 3 → ℝ) (![0, Complex.I, 0] : Fin 3 → ℂ) := by
  let d : Fin 3 → ℂ := ![0, Complex.I, 0]
  let s : Fin 3 → ℝ := ![1, 1, 0]
  have hs : Antitone s := by intro i j hij; fin_cases i <;> fin_cases j <;> norm_num [s] at *
  let e : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hx : Antitone ((fun i ↦ ‖d i‖) ∘ e) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> norm_num [e, Equiv.swap_apply_def, d] at *
  have sort := Tuple.unique_antitone hx (Tuple.antitone_sortDesc (fun i ↦ ‖d i‖))
  apply (exists_diagonal_with_singularValues_iff (n := 2) s hs (fun i ↦ by
    fin_cases i <;> norm_num [s]) d).mpr
  dsimp only; rw [← sort]
  constructor
  · intro p; apply sum_le_sum; intro i _; fin_cases i <;> norm_num [d, e, Equiv.swap_apply_def, s]
  · norm_num [Fin.sum_univ_succ, d, e, Equiv.swap_apply_def, s, Fin.last]

-- In dimension one the two inequalities give opposite directions, so the modulus must match.
example (s : ℝ) (hs : 0 ≤ s) (z : ℂ) : Realized (fun _ : Fin 1 ↦ s) (fun _ ↦ z) ↔ ‖z‖ = s := by
  rw [Realized, exists_diagonal_with_singularValues_iff (n := 0) _ antitone_const (fun _ ↦ hs)]
  simp [le_antisymm_iff]; intro h; constructor <;> intro h' <;> linarith

end MathlibExtTest.LinearAlgebra.Matrix.PrescribedDiagonalSingularValues
