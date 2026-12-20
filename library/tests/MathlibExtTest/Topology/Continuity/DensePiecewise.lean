/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Continuity.DensePiecewise

/-! # Continuity on the boundary of a half-line and cancellation on the real line -/

open Function Set Topology

namespace DensePiecewiseTest

open Classical in
example : ContinuousAt ((Ici (0 : ℝ)).piecewise id (fun x : ℝ ↦ x ^ 2)) 0 := by
  have hs : ContinuousAt (fun x : ℝ ↦ x ^ 2) 0 := continuousAt_id.pow 2
  apply (continuousAt_piecewise_iff_eq_on_frontier (by simp : (0 : ℝ) ∈ frontier (Ici 0))
    continuousAt_id hs).mpr
  norm_num

open Classical in
example : ¬ ContinuousAt ((Ici (0 : ℝ)).piecewise (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1)) 0 := by
  intro hp
  have he := (continuousAt_piecewise_iff_eq_on_frontier (by simp : (0 : ℝ) ∈ frontier (Ici 0))
    continuousAt_const continuousAt_const).mp hp
  exact zero_ne_one he

open Classical in
private noncomputable abbrev splice := (range (Rat.cast : ℚ → ℝ)).piecewise id (fun x : ℝ ↦ x ^ 2)

-- Zero is the other point of agreement; −1, despite being rational, is not one.
example : ContinuousAt splice 0 ∧ ¬ ContinuousAt splice (-1) := by
  refine ⟨(continuousAt_rat_id_irrational_sq_iff 0).mpr (Or.inl rfl), fun hc ↦ ?_⟩
  have he := (continuousAt_rat_id_irrational_sq_iff (-1)).mp hc
  norm_num at he

example : (∃ x : ℝ, ContinuousAt splice x) ∧ ¬ Continuous splice := by
  obtain ⟨hone, htwo⟩ := rat_id_irrational_sq_continuousAt_one_not_two
  exact ⟨⟨1, hone⟩, fun hc ↦ htwo hc.continuousAt⟩

-- The decomposition also works for a prescribed nonconstant sum, not just for zero.
example : ∃ f g : ℝ → ℝ, ¬ ContinuousAt f 3 ∧ ¬ ContinuousAt g 3 ∧ f 3 + g 3 = 9 := by
  obtain ⟨f, g, hf, hg, he⟩ := exists_nowhere_continuous_summands
    (fun x : ℝ ↦ x ^ 2) (continuous_id.pow 2)
  refine ⟨f, g, hf 3, hg 3, ?_⟩
  calc f 3 + g 3 = (3 : ℝ) ^ 2 := congrFun he 3
       _ = 9 := by norm_num

example : ¬ ∀ f g : ℝ → ℝ, Continuous (f + g) → Continuous f ∨ Continuous g := by
  obtain ⟨f, g, hf, hg, hs⟩ := exists_nowhere_continuous_continuous_add
  intro h
  rcases h f g hs with hcf | hcg
  · exact hf 0 hcf.continuousAt
  · exact hg 0 hcg.continuousAt

end DensePiecewiseTest
