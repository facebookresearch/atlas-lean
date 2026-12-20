/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Sequences.RatioTest

/-! # Sequence ratio tests on signed geometric progressions -/

open Filter Topology Set

namespace RatioTestExamples

private lemma ratio (r : ℝ) (hr : r ≠ 0) (n : ℕ) :
    |r ^ (n + 1)| / |r ^ n| = |r| := by
  rw [pow_succ, abs_mul]
  field_simp [pow_ne_zero n hr]

private noncomputable def decay (n : ℕ) : ℝ := (-1 / 2 : ℝ) ^ n
private def growth (n : ℕ) : ℝ := (-2 : ℝ) ^ n
private lemma decay_ne (n : ℕ) : decay n ≠ 0 := pow_ne_zero _ (by norm_num)
private lemma growth_ne (n : ℕ) : growth n ≠ 0 := pow_ne_zero _ (by norm_num)
private lemma decay_ratio (n : ℕ) : |decay (n+1)| / |decay n| = 1 / 2 := by
  rw [decay, decay, ratio _ (by norm_num)]; norm_num
private lemma growth_ratio (n : ℕ) : |growth (n+1)| / |growth n| = 2 := by
  rw [growth, growth, ratio _ (by norm_num)]; norm_num

example : Tendsto decay atTop (𝓝 0) :=
  Real.tendsto_zero_of_eventually_abs_ratio_le decay_ne (by norm_num : (1/2 : ℝ) < 1)
    (.of_forall fun n ↦ (decay_ratio n).le)

example : ¬ BddAbove (range fun n ↦ |growth n|) :=
  Real.not_bddAbove_abs_of_eventually_le_ratio growth_ne (by norm_num : (1:ℝ) < 2)
    (.of_forall fun n ↦ (growth_ratio n).ge)

-- Use both strict cases of the finite-limit criterion.
example : Tendsto decay atTop (𝓝 0) ∧ ¬ ∃ a, Tendsto growth atTop (𝓝 a) := by
  have hd : Tendsto (fun n ↦ |decay (n+1)| / |decay n|) atTop (𝓝 (1/2 : ℝ)) := by
    simp [decay_ratio]
  have hg : Tendsto (fun n ↦ |growth (n+1)| / |growth n|) atTop (𝓝 (2 : ℝ)) := by
    simp [growth_ratio]
  exact ⟨(Real.sequence_ratio_test decay_ne hd).1 (by norm_num),
    ((Real.sequence_ratio_test growth_ne hg).2 (by norm_num)).2⟩

example : Tendsto decay atTop (𝓝 0) := by
  apply Real.tendsto_zero_of_limsup_abs_ratio_lt_one decay_ne
  simp only [decay_ratio, limsup_const]
  exact EReal.coe_lt_coe (by norm_num : (1 / 2 : ℝ) < 1)

example : ¬ BddAbove (range fun n ↦ |growth n|) := by
  apply Real.not_bddAbove_abs_of_one_lt_liminf_ratio growth_ne
  simp only [growth_ratio, liminf_const]
  exact EReal.coe_lt_coe (by norm_num : (1 : ℝ) < 2)

-- The boundary ratio 1 gives neither of the two conclusions for the constant-one sequence.
example : (∀ n : ℕ, |(fun _ : ℕ ↦ (1 : ℝ)) (n+1)| / |1| = (1 : ℝ)) ∧
    ¬ Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) ∧
    BddAbove (range fun _ : ℕ ↦ |(1 : ℝ)|) := by simp

end RatioTestExamples
