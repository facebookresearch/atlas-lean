/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NashProductMaximizerGains
import Mathlib.Tactic

/-! # Nash bargaining: both players gain at a maximizer of the Nash product

Tests: under the theorem's hypotheses the maximal Nash product is positive; for the feasible set
that is the disagreement point alone, which has no pair strictly better for both players, the
conclusion fails at its only point; and the general form applies to a feasible set that is neither
convex nor contains the disagreement point. -/

namespace NashProductMaximizerGainsTest

open MathlibExt.GameTheory.NashBargainingSolution

-- Under the theorem's hypotheses, the Nash product is positive at a maximizer.
example {S : Set (ℝ × ℝ)} (hS : IsCompact S) (hconv : Convex ℝ S) {d : ℝ × ℝ} (hd : d ∈ S)
    (hstrict : ∃ s ∈ S, d.1 < s.1 ∧ d.2 < s.2) {z : ℝ × ℝ}
    (hz : z ∈ {s ∈ S | d.1 ≤ s.1 ∧ d.2 ≤ s.2})
    (hmax : IsMaxOn (fun s : ℝ × ℝ ↦ (s.1 - d.1) * (s.2 - d.2))
      {s ∈ S | d.1 ≤ s.1 ∧ d.2 ≤ s.2} z) :
    0 < (z.1 - d.1) * (z.2 - d.2) := by
  obtain ⟨h₁, h₂⟩ := fst_lt_fst_and_snd_lt_snd_of_isMaxOn hS hconv hd hstrict hz hmax
  exact mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)

-- The feasible set `{d}` is compact and convex and contains `d`, and `d` maximizes the Nash
-- product on it, but neither player gains: the strictly better pair cannot be dropped.
example (d : ℝ × ℝ) :
    IsCompact ({d} : Set (ℝ × ℝ)) ∧ Convex ℝ ({d} : Set (ℝ × ℝ)) ∧
      IsMaxOn (fun s : ℝ × ℝ ↦ (s.1 - d.1) * (s.2 - d.2))
        {s ∈ ({d} : Set (ℝ × ℝ)) | d.1 ≤ s.1 ∧ d.2 ≤ s.2} d ∧
      ¬ (d.1 < d.1 ∧ d.2 < d.2) := by
  refine ⟨isCompact_singleton, convex_singleton d, fun s hs => ?_, fun h => lt_irrefl _ h.1⟩
  obtain ⟨rfl, -⟩ := hs
  exact le_rfl

-- The general form on the two-point set `{(2, 1), (1, 2)}`, which is not convex and does not
-- contain `d = (0, 0)`: the pair `(2, 1)` maximizes the Nash product, and both players gain.
example : (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 := by
  have hmax : IsMaxOn (fun s : ℝ × ℝ ↦ (s.1 - (0 : ℝ × ℝ).1) * (s.2 - (0 : ℝ × ℝ).2))
      {s ∈ ({(2, 1), (1, 2)} : Set (ℝ × ℝ)) | (0 : ℝ × ℝ).1 ≤ s.1 ∧ (0 : ℝ × ℝ).2 ≤ s.2}
      (2, 1) := by
    rintro s ⟨hs, -⟩
    rcases hs with rfl | rfl <;> norm_num
  exact fst_lt_fst_and_snd_lt_snd_of_isMaxOn_of_exists_lt
    ⟨(2, 1), by simp, by norm_num, by norm_num⟩ ⟨by simp, by norm_num, by norm_num⟩ hmax

end NashProductMaximizerGainsTest
