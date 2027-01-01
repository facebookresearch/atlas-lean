/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.RealNumbers.SeparatedExtrema
import Mathlib.Order.Interval.Set.Basic

/-!
# Separated real sets: closed, touching and equal sets

Concrete consumers of `MathlibExt.Analysis.RealNumbers.SeparatedExtrema`: the closed intervals
`[0, 1]` and `[2, 3]`, whose supremum `1` and infimum `2` differ; the open intervals `(0, 1)` and
`(1, 2)`, which touch at `1` without containing it; and two copies of `{5}`, where the supremum and
the infimum are equal.
-/

open Set Real

namespace SeparatedExtremaTest

/-! ### Two closed intervals -/

private lemma closed_sep : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (2 : ℝ) 3, a ≤ b :=
  fun _ ha _ hb => by linarith [ha.2, hb.1]

example : BddAbove (Icc (0 : ℝ) 1) ∧ BddBelow (Icc (2 : ℝ) 3) :=
  let h := bddAbove_bddBelow_sSup_le_sInf_of_forall_le (nonempty_Icc.2 zero_le_one)
    (nonempty_Icc.2 (by norm_num)) closed_sep
  ⟨h.1, h.2.1⟩

-- The supremum `1` of `[0, 1]` is at most the infimum `2` of `[2, 3]`.
example : sSup (Icc (0 : ℝ) 1) ≤ sInf (Icc (2 : ℝ) 3) :=
  (bddAbove_bddBelow_sSup_le_sInf_of_forall_le (nonempty_Icc.2 zero_le_one)
    (nonempty_Icc.2 (by norm_num)) closed_sep).2.2.2.2

/-! ### Two open intervals touching at `1` -/

private lemma open_sep : ∀ a ∈ Ioo (0 : ℝ) 1, ∀ b ∈ Ioo (1 : ℝ) 2, a ≤ b :=
  fun _ ha _ hb => by linarith [ha.2, hb.1]

-- Neither set contains `1`, but `1` is the least upper bound of the first set.
example : IsLUB (Ioo (0 : ℝ) 1) (sSup (Ioo (0 : ℝ) 1)) ∧ sSup (Ioo (0 : ℝ) 1) = 1 :=
  ⟨(bddAbove_bddBelow_sSup_le_sInf_of_forall_le (nonempty_Ioo.2 zero_lt_one)
    (nonempty_Ioo.2 one_lt_two) open_sep).2.2.1, csSup_Ioo zero_lt_one⟩

/-! ### Two copies of one point -/

-- With `A = B = {5}` the inequality is an equality, as both sides are `5`.
example : sSup ({5} : Set ℝ) ≤ sInf ({5} : Set ℝ) ∧ sSup ({5} : Set ℝ) = sInf ({5} : Set ℝ) := by
  refine ⟨(bddAbove_bddBelow_sSup_le_sInf_of_forall_le (singleton_nonempty 5)
    (singleton_nonempty 5) fun a ha b hb => ?_).2.2.2.2, by simp⟩
  rw [mem_singleton_iff.1 ha, mem_singleton_iff.1 hb]

end SeparatedExtremaTest
