/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.VerifiableRewards.GroupSize

/-!
# Groups of answers that carry a signal: examples

Exact numbers for groups of right and wrong answers and for three kinds. The answers in each example
are independent with the stated common law.

* answers right with probability `1/2`: `1/4` informative groups per answer for groups of two and of
  three, `7/32` for groups of `4`;
* answers right with probability `1/10`: `9/100` for groups of two and of three, and the exact value
  for groups of eight;
* answers all wrong or all right: no informative group;
* three groups of two answers right with probability `1/2`: `3/2` informative groups on average;
* three equally likely kinds: `1/3` per answer for groups of two, `8/27` for groups of three, and
  three different kinds with probability `2/9`;
* three kinds with probabilities `1/2`, `1/2` and `0`: groups of two and of three are as good;
* the mean sum of the squares of the centred rewards of `4` answers right with probability `1/2`.
-/

namespace CSLibExtTest.MachineLearning.GroupSize

open Finset Cslib.MachineLearning.GroupSize MathlibExt.Probability.FiniteProbability
open MathlibExt.InformationTheory (bernoulliMass)

/-- **For answers right with probability $1/2$, groups of two and of three give $1/4$ informative
groups per answer and groups of $4$ give $7/32$.** -/
theorem half_right :
    informativeProb (bernoulliMass (1 / 2)) 2 / 2 = 1 / 4 ∧
    informativeProb (bernoulliMass (1 / 2)) 3 / 3 = 1 / 4 ∧
    informativeProb (bernoulliMass (1 / 2)) 4 / 4 = 7 / 32 := by
  obtain ⟨h, -⟩ := two_kinds_group_sizes (p := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_⟩ <;> rw [h] <;> norm_num

/-- **For answers right with probability $1/10$, groups of two and of three give $9/100$ informative
groups per answer, and groups of eight give $(1 - 0.1^8 - 0.9^8)/8$.** -/
theorem one_in_ten :
    informativeProb (bernoulliMass (1 / 10)) 2 / 2 = 9 / 100 ∧
    informativeProb (bernoulliMass (1 / 10)) 3 / 3 = 9 / 100 ∧
    informativeProb (bernoulliMass (1 / 10)) 8 / 8 = 28476639 / 400000000 := by
  obtain ⟨h, -⟩ := two_kinds_group_sizes (p := 1 / 10) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_⟩ <;> rw [h] <;> norm_num

/-- **When every answer is wrong, or every answer is right, no group of at least one answer is
informative.** -/
theorem all_alike (G : ℕ) (hG : 1 ≤ G) :
    informativeProb (bernoulliMass 0) G = 0 ∧ informativeProb (bernoulliMass 1) G = 0 := by
  obtain ⟨h0, -⟩ := two_kinds_group_sizes (p := 0) le_rfl zero_le_one
  obtain ⟨h1, -⟩ := two_kinds_group_sizes (p := 1) zero_le_one le_rfl
  have hG0 : G ≠ 0 := by omega
  rw [h0, h1]
  constructor <;> simp [zero_pow hG0]

/-- **Three groups of two answers right with probability $1/2$ contain on average $3/2$ informative
groups.** -/
theorem three_pairs :
    expectation (fun ω : Fin 3 → Fin 2 → Bool => ∏ k, ∏ i, bernoulliMass (1 / 2) (ω k i))
      (fun ω => ∑ k, if ∃ i j, ω k i ≠ ω k j then (1 : ℝ) else 0) = 3 / 2 := by
  have hp : ∑ b, bernoulliMass (1 / 2) b = 1 := by norm_num [bernoulliMass]
  rw [(informative_groups hp (G := 2) (by norm_num) 3).2]
  obtain ⟨h, -⟩ := two_kinds_group_sizes (p := 1 / 2) (by norm_num) (by norm_num)
  rw [h]
  norm_num

-- Three equally likely kinds of answers.
@[nolint docBlame]
noncomputable def thirds : Fin 3 → ℝ := fun _ => 1 / 3

/-- **For three equally likely kinds, groups of two give $1/3$ informative groups per answer and
groups of three give $8/27$; three answers are of three different kinds with probability $2/9$.** -/
theorem three_kinds :
    informativeProb thirds 2 / 2 = 1 / 3 ∧ informativeProb thirds 3 / 3 = 8 / 27 ∧
    (∑ a, ∑ b, ∑ c, if a ≠ b ∧ b ≠ c ∧ a ≠ c then thirds a * thirds b * thirds c else 0) =
      2 / 9 := by
  have h2 : informativeProb thirds 2 = 2 / 3 := by
    simp only [informativeProb, thirds, Fin.sum_univ_three]
    norm_num
  have h3 : informativeProb thirds 3 = 8 / 9 := by
    simp only [informativeProb, thirds, Fin.sum_univ_three]
    norm_num
  have h0 : ∀ a, 0 ≤ thirds a := fun _ => by norm_num [thirds]
  have h1 : ∑ a, thirds a = 1 := by simp only [thirds, Fin.sum_univ_three]; norm_num
  obtain ⟨hT, -⟩ := informative_per_answer h0 h1
  refine ⟨by rw [h2]; norm_num, by rw [h3]; norm_num, ?_⟩
  rw [← hT, h2, h3]
  norm_num

-- Two kinds of positive probability among three.
@[nolint docBlame]
noncomputable def halves : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]

/-- **For three kinds with probabilities $1/2$, $1/2$ and $0$, groups of two and of three give the
same number of informative groups per answer.** -/
theorem two_of_three_kinds : informativeProb halves 3 / 3 = informativeProb halves 2 / 2 := by
  have h0 : ∀ a, 0 ≤ halves a := fun a => by fin_cases a <;> norm_num [halves]
  have h1 : ∑ a, halves a = 1 := by simp only [halves, Fin.sum_univ_three]; norm_num
  obtain ⟨-, -, heq, -⟩ := informative_per_answer h0 h1
  rw [heq]
  calc (univ.filter fun a => 0 < halves a).card ≤ (univ.erase (2 : Fin 3)).card :=
        Finset.card_le_card fun a ha => by
          simp only [mem_filter, mem_univ, true_and] at ha
          refine mem_erase.2 ⟨?_, mem_univ a⟩
          rintro rfl
          norm_num [halves] at ha
    _ = 2 := by simp

/-- **For answers right with probability $1/2$, the expected sum of the squared centred rewards of a
group of $4$ is $3/4$.** -/
theorem centred_squares_example :
    expectation (fun ω : Fin 4 → Bool => ∏ i, bernoulliMass (1 / 2) (ω i))
      (fun ω => ∑ i, ((fun b : Bool => if b then (1 : ℝ) else 0) (ω i) -
        sampleMean fun j => (fun b : Bool => if b then (1 : ℝ) else 0) (ω j)) ^ 2) = 3 / 4 := by
  have hp : ∑ b, bernoulliMass (1 / 2) b = 1 := by norm_num [bernoulliMass]
  obtain ⟨h, hv, -⟩ := squared_signal hp (G := 4) (by norm_num) fun b => if b then 1 else 0
  rw [h, hv]
  norm_num

end CSLibExtTest.MachineLearning.GroupSize
