/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.ApproxRank

/-!
# Tests for the approximate rank of a sign matrix

The one-by-one sign matrix `[1]` has approximate rank one at tolerance `1 / 2`: the zero matrix
is `1` away from it, and `[1]` itself is within the tolerance.
-/

namespace MathlibExtTest.Computability.CommunicationComplexity.ApproxRank

open MathlibExt.Computability.CommunicationComplexity

/-- A one-by-one real matrix of rank zero is zero. -/
theorem entry_eq_zero_of_rank_eq_zero (M : Matrix Unit Unit ℝ) (h : M.rank = 0) :
    M () () = 0 := by
  rw [← Matrix.finrank_range_mulVecLin, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
  have := congrFun (LinearMap.congr_fun h fun _ => 1) ()
  simpa [Matrix.mulVec, dotProduct] using this

/-- The sign matrix `[1]` has approximate rank `1` at tolerance `1 / 2`. -/
example : approxRank (fun _ _ : Unit => (1 : ℝ)) (1 / 2) = 1 := by
  have hone : ∀ x y : Unit, |(1 : Matrix Unit Unit ℝ) x y - 1| ≤ 1 / 2 := by
    intro x y
    simp
  apply le_antisymm
  · exact Nat.sInf_le ⟨1, Matrix.rank_one, hone⟩
  · refine le_csInf ⟨1, 1, Matrix.rank_one, hone⟩ ?_
    rintro r ⟨M, hM, hF⟩
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have h := hF () ()
      rw [entry_eq_zero_of_rank_eq_zero M hM] at h
      norm_num at h
    · exact hr

/-- The zero matrix is not within `1 / 2` of `[1]`, so tolerance `1 / 2` cannot reach rank `0`. -/
example : ¬ ∀ x y : Unit, |(0 : Matrix Unit Unit ℝ) x y - 1| ≤ 1 / 2 := by
  intro h
  have := h () ()
  norm_num at this

end MathlibExtTest.Computability.CommunicationComplexity.ApproxRank
