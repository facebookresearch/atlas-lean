/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ContinuousTuranOpxDStackTwo
import MathlibExt.Combinatorics.ContinuousTuranMonotonicity

/-!
# Tests for two-layer stacks

The examples include an infinite planar pattern and a two-point pattern with constant
first coordinate and nonintegral layer spacing.
-/

namespace MathlibExtTest.Combinatorics.ContinuousTuranOpxDStackTwo

open Asymptotics Filter MetaMathlibExt Set

private lemma unit_segment (n : ℝ) (hn : 1 ≤ n) :
    opx n (Icc 0 1 ×ˢ {0}) = n := by
  simpa using opx_horizontal_segment (a := 0) (b := 0) zero_le_one hn

private theorem horizontal_segment {c : ℝ} (hc : 0 < c) :
    (fun n : ℝ => opxD 3 n {v | (v 0, v 1) ∈ Icc 0 1 ×ˢ ({0} : Set ℝ) ∧
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ 2 ∧ v 2 = i * c}) =Θ[atTop] (fun n : ℝ => n ^ (5 / 2 : ℝ)) := by
  apply opxD_stack_two_isTheta _ _ hc
  · exact ⟨(0, 0), by simp, (1, 0), by simp, by simp⟩
  · apply IsBigO.of_bound'
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [unit_segment n hn]

private theorem vertical_pair :
    (fun n : ℝ => opxD 3 n {v | (v 0, v 1) ∈ ({(0, 0), (0, 1)} : Set (ℝ × ℝ)) ∧
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ 2 ∧ v 2 = i * (1 / 2)}) =Θ[atTop]
        (fun n : ℝ => n ^ (5 / 2 : ℝ)) := by
  apply opxD_stack_two_isTheta _ _ (by norm_num : (0 : ℝ) < 1 / 2)
  · exact ⟨(0, 0), by simp, (0, 1), by simp, by simp⟩
  · apply IsBigO.of_norm_eventuallyLE
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_of_nonneg (opx_nonneg ..)]
    have hrot := (opx_rotate_reflect n (Icc 0 1 ×ˢ {0})).1.trans (unit_segment n hn)
    refine (opx_mono_of_containsPattern n ?_).trans hrot.le
    refine ⟨id, id, fun _ _ _ _ _ => le_rfl, fun _ _ _ _ _ => le_rfl, ?_⟩
    rintro p (rfl | hp)
    · exact ⟨(0, 0), by simp, by simp⟩
    · rw [mem_singleton_iff] at hp
      exact ⟨(1, 0), by simp, by simp [hp]⟩

end MathlibExtTest.Combinatorics.ContinuousTuranOpxDStackTwo
