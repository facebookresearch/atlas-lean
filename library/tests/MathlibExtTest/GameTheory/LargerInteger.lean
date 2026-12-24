/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.LargerInteger
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Tactic

/-! # Ties, attained pure replies and the unbounded geometric opponent -/

open Filter MeasureTheory ProbabilityTheory Set
open MathlibExt.GameTheory.LargerInteger

namespace MathlibExtTest.LargerInteger

private noncomputable abbrev pick (k : ℕ) := (Measure.dirac k).toProbabilityMeasure

-- A winner already receiving one need not have a strict improvement, but the loser does.
example (a b : ℕ) (lt : a < b) :
    gain (pick b) (pick a) = 1 ∧ gain (pick b) (pick b) = 0 ∧ gain (pick b) (pick (b + 1)) = -1 := by
  have pay (i j : ℕ) : gain (pick i) (pick j) = transfer i j := by
    change (∫ k, ∫ l, transfer k l ∂Measure.dirac j ∂Measure.dirac i) = _
    simp only [integral_dirac]
  simp [pay, transfer, lt]

private noncomputable def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
private noncomputable abbrev geom := (geometricMeasure half).toProbabilityMeasure

-- Against a geometric opponent, the sure-win supremum is not attained by any mixed law.
example : ¬ ∃ μ, gain μ geom = 1 := by
  rw [(best_reply_attainment geom).1]
  rintro ⟨k, h⟩
  have nz : half ≠ 0 := by intro e; have := congrArg Subtype.val e; norm_num [half] at this
  have no : half ≠ 1 := by intro e; have := congrArg Subtype.val e; norm_num [half] at this
  have pos := geometricMeasure_real_singleton_pos nz no (k + 1)
  have incl : ({k + 1} : Set ℕ) ⊆ Ioi k := singleton_subset_iff.mpr (Nat.lt_succ_self k)
  exact pos.not_ge ((measureReal_mono (μ := geometricMeasure half) incl).trans_eq h)

-- Index 1 means the positive integer two. It beats the geometric law with probability 1/2,
-- ties with probability 1/4 and loses with probability 1/4, giving expected gain 1/4.
example : gain (pick 1) geom = 1 / 4 := by
  rw [pure_gain_eq]
  have hp : half ≠ 0 := by intro h; have := congrArg Subtype.val h; norm_num [half] at this
  have atom (k : ℕ) := geometricMeasure_real_singleton hp k
  have hlt : Iio (1 : ℕ) = {0} := by ext i; simp
  have hle : Iic (1 : ℕ) = {0} ∪ {1} := by ext i; simp; omega
  change (geometricMeasure half).real (Iio 1) - (geometricMeasure half).real (Ioi 1) = _
  rw [hlt, ← compl_Iic, measureReal_compl measurableSet_Iic, hle,
    measureReal_union (by simp) (measurableSet_singleton _), probReal_univ, atom, atom]
  norm_num [half]

end MathlibExtTest.LargerInteger
