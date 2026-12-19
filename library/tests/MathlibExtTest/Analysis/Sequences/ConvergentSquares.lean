/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Sequences.ConvergentSquares
import Mathlib.Tactic.NormNum.RealSqrt

/-! # Eventually constant signs, alternating signs, and the zero-square boundary -/

open Filter Topology

namespace ConvergentSquaresTest

private def spike (n : ℕ) : ℝ := if n = 0 then -2 else 2
private def alt (n : ℕ) : ℝ := if Even n then 2 else -2

private lemma spike_sq (n : ℕ) : spike n ^ 2 = 4 := by unfold spike; split <;> norm_num
private lemma alt_sq (n : ℕ) : alt n ^ 2 = 4 := by unfold alt; split <;> norm_num

-- Eventual positivity is enough even though the first term is negative.
example : Tendsto spike atTop (𝓝 2) := by
  have h : Tendsto (fun n ↦ spike n ^ 2) atTop (𝓝 4) := by simp [spike_sq]
  have hpos := (Real.tendsto_signed_roots_iff_eventual_sign (by norm_num : (0 : ℝ) < 4) h).1
  have hr : Real.sqrt 4 = 2 := by norm_num
  rw [hr] at hpos
  exact hpos.mpr ((eventually_ne_atTop (0 : ℕ)).mono fun n hn ↦ by norm_num [spike, hn])

-- Extract eventual positivity from convergence even when the first term has the opposite sign.
example : ∀ᶠ n in atTop, 0 < spike n := by
  have h : Tendsto (fun n ↦ spike n ^ 2) atTop (𝓝 4) := by simp [spike_sq]
  apply ((Real.tendsto_signed_roots_iff_eventual_sign (by norm_num : (0 : ℝ) < 4) h).1).mp
  have hr : Real.sqrt 4 = 2 := by norm_num
  rw [hr]
  exact tendsto_const_nhds.congr' ((eventually_ne_atTop (0 : ℕ)).mono fun n hn ↦ by simp [spike, hn])

-- Use both directions of the negative criterion at the constant negative root.
example : (∀ᶠ _ : ℕ in atTop, (-2 : ℝ) < 0) ∧ Tendsto (fun _ : ℕ ↦ (-2 : ℝ)) atTop (𝓝 (-2)) := by
  have h : Tendsto (fun _ : ℕ ↦ (-2 : ℝ) ^ 2) atTop (𝓝 4) := by norm_num
  have crit := (Real.tendsto_signed_roots_iff_eventual_sign
    (x := fun _ ↦ -2) (by norm_num : (0 : ℝ) < 4) h).2
  rw [show Real.sqrt 4 = 2 by norm_num] at crit
  exact ⟨crit.mp tendsto_const_nhds, crit.mpr (.of_forall fun _ ↦ by norm_num)⟩

private lemma alt_diverges : ¬ ∃ a, Tendsto alt atTop (𝓝 a) := by
  have h : Tendsto (fun n ↦ alt n ^ 2) atTop (𝓝 4) := by simp [alt_sq]
  apply (Real.not_convergent_iff_subsequences_to_both_roots (by norm_num : (0 : ℝ) < 4) h).mpr
  have hr : Real.sqrt 4 = 2 := by norm_num
  rw [hr]
  refine ⟨⟨fun k ↦ 2 * k, ?_, by simp [alt, Function.comp_def]⟩,
    ⟨fun k ↦ 2 * k + 1, ?_, by simp [alt, Function.comp_def]⟩⟩
  all_goals intro i j hij; dsimp; omega

example : ∃ i : ℕ → ℕ, StrictMono i ∧ Tendsto (alt ∘ i) atTop (𝓝 2) := by
  have h : Tendsto (fun n ↦ alt n ^ 2) atTop (𝓝 4) := by simp [alt_sq]
  have e := ((Real.not_convergent_iff_subsequences_to_both_roots
    (by norm_num : (0 : ℝ) < 4) h).mp alt_diverges).1
  norm_num at e
  exact e

example : ∃ x : ℕ → ℝ, (∀ n, x n ^ 2 = 9) ∧ ¬ ∃ b, Tendsto x atTop (𝓝 b) :=
  Real.exists_nonconvergent_of_prescribed_positive_square 9 (by norm_num)

-- Zero cannot replace the strictly positive prescribed square.
example (x : ℕ → ℝ) (h : ∀ n, x n ^ 2 = 0) : Tendsto x atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr' (.of_forall fun n ↦ ?_)
  have hn : x n = 0 := by simpa using h n
  exact hn.symm

-- A rule claiming convergence can always be recovered from convergence of squares is false.
example : ¬ ∀ x : ℕ → ℝ, (∃ c : ℝ, Tendsto (fun n ↦ x n ^ 2) atTop (𝓝 c)) →
    ∃ b : ℝ, Tendsto x atTop (𝓝 b) := by
  obtain ⟨x, hsq, h⟩ := Real.exists_tendsto_sq_and_not_convergent
  exact fun hall ↦ h (hall x hsq)

end ConvergentSquaresTest
