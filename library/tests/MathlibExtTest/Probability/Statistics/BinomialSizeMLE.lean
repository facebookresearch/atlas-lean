/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.BinomialSizeMLE

/-! # Tests for binomial size likelihood maximization -/

open ProbabilityTheory

private noncomputable def third : unitInterval := ⟨1 / 3, by constructor <;> norm_num⟩

-- At the integral crossing q = 1/3 and z = 2, the neighboring sizes 5 and 6 have ratio one.
example : (binomial 6 third).real {2} / (binomial 5 third).real {2} = 1 := by
  rw [binomial_size_likelihood_ratio (by norm_num [third]) (by norm_num [third]) (by decide)]
  norm_num [third]

-- With two successes and q = 1/3, the crossing is the cap 6; exactly sizes 5 and 6 maximize.
example (w : ℕ) (hw : w ∈ Set.Icc 2 6) :
    IsMaxOn (fun n => (binomial n third).real {2}) (Set.Icc 2 6) w ↔ w = 5 ∨ w = 6 := by
  rw [isMaxOn_binomial_size_iff_floor (q := third) (by norm_num [third]) (by norm_num [third])
    hw.1 hw.2]
  norm_num [third]
  constructor
  · rintro (rfl | ⟨_, he⟩)
    · omega
    · left
      exact_mod_cast (by linarith : (w : ℝ) = 5)
  · rintro (rfl | rfl) <;> norm_num

-- With the cap lowered to 5, below the same crossing at 6, only size 5 maximizes.
example (w : ℕ) (hw : w ∈ Set.Icc 2 5) :
    IsMaxOn (fun n => (binomial n third).real {2}) (Set.Icc 2 5) w ↔ w = 5 := by
  rw [isMaxOn_binomial_size_iff (q := third) (by norm_num [third]) (by norm_num [third]) hw.1 hw.2]
  have hw' : (w : ℝ) ≤ 5 := by exact_mod_cast hw.2
  norm_num [third]
  constructor
  · rintro ⟨_, he | he⟩
    · exact he
    · exact_mod_cast (by linarith : (w : ℝ) = 5)
  · rintro rfl
    norm_num

-- With positive data and a nonintegral crossing (2 / (3/5) = 10/3), the sole MLE is 3.
example (w : ℕ) (hw : w ∈ Set.Icc 2 7) :
    let q : unitInterval := ⟨3 / 5, by constructor <;> norm_num⟩
    IsMaxOn (fun n => (binomial n q).real {2}) (Set.Icc 2 7) w ↔ w = 3 := by
  dsimp only
  rw [isMaxOn_binomial_size_iff_floor (by norm_num) (by norm_num) hw.1 hw.2]
  norm_num
  rw [show ⌊(10 / 3 : ℝ)⌋₊ = 3 from (Nat.floor_eq_iff (by norm_num)).2 (by norm_num)]
  change (w = 3 ∨ _) ↔ _
  constructor
  · rintro (he | ⟨_, he⟩)
    · exact he
    · have h₁ : 2 < (w : ℝ) := by linarith
      have h₂ : (w : ℝ) < 3 := by linarith
      have hn₁ : 2 < w := by exact_mod_cast h₁
      have hn₂ : w < 3 := by exact_mod_cast h₂
      omega
  · exact Or.inl

-- With zero successes and 0 < q < 1, size zero is the unique maximizer on [0, y].
example (q : unitInterval) (h₀ : 0 < (q : ℝ)) (h₁ : (q : ℝ) < 1) {y w : ℕ} (hw : w ≤ y) :
    IsMaxOn (fun n => (binomial n q).real {0}) (Set.Icc 0 y) w ↔ w = 0 := by
  rw [isMaxOn_binomial_size_iff_floor h₀ h₁ (Nat.zero_le _) hw]
  have hpos : (w : ℝ) + 1 ≠ 0 := by positivity
  simp [hpos]
