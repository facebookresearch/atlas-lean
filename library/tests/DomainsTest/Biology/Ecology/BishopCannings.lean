/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.BishopCannings
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Checks for Bishop–Cannings, Haigh's condition, and regular ESSs -/

open Matrix
open Domains.Biology.Ecology.BishopCannings
open MathlibExt.Biology.Dynamics.Replicator (IsESS)
open MathlibExt.Biology.Dynamics.AsymmetricESS (IsMixed)

-- Hawk–Dove game `A = [[-1, 2], [0, 1]]` with interior regular ESS `p = (1/2, 1/2)`.
private def hawkDove : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-1, 2; 0, 1]

private noncomputable def hdMix : Fin 2 → ℝ :=
  ![1 / 2, 1 / 2]

private lemma hdMix_isMixed : IsMixed hdMix := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> norm_num [hdMix]
  · simp [Fin.sum_univ_two, hdMix]
    norm_num

private lemma hdMix_isESS : IsESS hawkDove hdMix := by
  refine isESS_of_regular hawkDove hdMix hdMix_isMixed ?_ ?_ ?_
  · intro i _
    fin_cases i <;>
      simp [hawkDove, hdMix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  · intro j hj
    fin_cases j <;> simp [hdMix] at hj
  · intro x hx hsum _
    have hx1 : x 1 = -x 0 := by
      simp only [Fin.sum_univ_two] at hsum
      linarith
    have hx0 : x 0 ≠ 0 := by
      intro h0
      apply hx
      ext i
      fin_cases i
      · exact h0
      · simp [hx1, h0]
    have hquad : x ⬝ᵥ (hawkDove *ᵥ x) = -2 * (x 0) ^ 2 := by
      simp only [hawkDove, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hx1]
      ring
    have hsq : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero hx0
    linarith

-- No nested ESS supports: pure Hawk `(1, 0)` and pure Dove `(0, 1)` are not ESSs in Hawk–Dove.
example : ¬ IsESS hawkDove ![1, 0] := by
  refine not_isESS_of_support_subset hawkDove hdMix ![1, 0] hdMix_isESS ?_ ?_ ?_
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> norm_num
    · simp [Fin.sum_univ_two]
  · intro heq
    have h0 := congr_fun heq 0
    norm_num [hdMix] at h0
  · intro i _
    fin_cases i <;> norm_num [hdMix]

example : ¬ IsESS hawkDove ![0, 1] := by
  refine not_isESS_of_support_subset hawkDove hdMix ![0, 1] hdMix_isESS ?_ ?_ ?_
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> norm_num
    · simp [Fin.sum_univ_two]
  · intro heq
    have h0 := congr_fun heq 0
    norm_num [hdMix] at h0
  · intro i _
    fin_cases i <;> norm_num [hdMix]

-- Haigh's condition on the tangent vector `(1, -1)` of the interior Hawk–Dove ESS.
example : (![1, -1] : Fin 2 → ℝ) ⬝ᵥ (hawkDove *ᵥ ![1, -1]) < 0 := by
  refine haigh_condition hawkDove hdMix hdMix_isESS ![1, -1] ?_ ?_ ?_
  · intro h0
    have := congr_fun h0 0
    norm_num at this
  · simp [Fin.sum_univ_two]
  · intro i _
    fin_cases i <;> norm_num [hdMix]

-- 3-strategy boundary regular ESS: Hawk–Dove plus a third strategy (weakly dominated by Dove)
-- that earns strictly less than `hdBoundary ⬝ᵥ (hdDominated *ᵥ hdBoundary) = 1/2` against
-- `hdBoundary`.
private def hdDominated : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-1, 2, 0; 0, 1, 0; 0, 0, 0]

private noncomputable def hdBoundary : Fin 3 → ℝ :=
  ![1 / 2, 1 / 2, 0]

private lemma hdBoundary_isESS : IsESS hdDominated hdBoundary := by
  refine isESS_of_regular hdDominated hdBoundary ?_ ?_ ?_ ?_
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> norm_num [hdBoundary]
    · simp [Fin.sum_univ_three, hdBoundary]
      norm_num
  · intro i hi
    fin_cases i
    · simp [hdDominated, hdBoundary, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      norm_num
    · simp [hdDominated, hdBoundary, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      norm_num
    · simp [hdBoundary] at hi
  · intro j hj
    fin_cases j
    · simp [hdBoundary] at hj
    · simp [hdBoundary] at hj
    · simp [hdDominated, hdBoundary, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      norm_num
  · intro x hx hsum hsupp
    have hx2 : x 2 = 0 := by
      by_contra h2
      have hpos := hsupp 2 h2
      simp [hdBoundary] at hpos
    have hx1 : x 1 = -x 0 := by
      simp only [Fin.sum_univ_three, hx2, add_zero] at hsum
      linarith
    have hx0 : x 0 ≠ 0 := by
      intro h0
      apply hx
      ext i
      fin_cases i
      · exact h0
      · simp [hx1, h0]
      · exact hx2
    have hquad : x ⬝ᵥ (hdDominated *ᵥ x) = -2 * (x 0) ^ 2 := by
      simp only [hdDominated, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        hx2]
      rw [hx1]
      ring
    have hsq : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero hx0
    linarith

-- Boundary ESS support exclusion: `(1, 0, 0)` has support strictly inside `{0, 1}`.
example : ¬ IsESS hdDominated ![1, 0, 0] := by
  refine not_isESS_of_support_subset hdDominated hdBoundary ![1, 0, 0] hdBoundary_isESS ?_ ?_ ?_
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> norm_num
    · simp [Fin.sum_univ_three]
  · intro heq
    have h0 := congr_fun heq 0
    norm_num [hdBoundary] at h0
  · intro i hi
    fin_cases i
    · norm_num [hdBoundary]
    · norm_num at hi
    · norm_num at hi

-- Boundary ESS Haigh condition on `(1, -1, 0)` supported in `{0, 1}`.
example : (![1, -1, 0] : Fin 3 → ℝ) ⬝ᵥ (hdDominated *ᵥ ![1, -1, 0]) < 0 := by
  refine haigh_condition hdDominated hdBoundary hdBoundary_isESS ![1, -1, 0] ?_ ?_ ?_
  · intro h0
    have := congr_fun h0 0
    norm_num at this
  · simp [Fin.sum_univ_three]
  · intro i hi
    fin_cases i
    · norm_num [hdBoundary]
    · norm_num [hdBoundary]
    · norm_num at hi
