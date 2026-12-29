/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.RewardForTheFormat

/-!
# Tests for a reward for the format of an answer

* The example of four answers, with masses `1/10` for right and formatted and `3/10` for each of
  the three other cells, and `a = 0`: the probability of a right answer is `2/5` without a format
  reward and `5/14` for `e^b = 2`, decreases with `b` and tends to `1/4`; the odds ratio is `1/3`
  for all `a` and `b`; the probability of a right answer under the tilted law is the share
  computed from the four masses; without rewards the tilted law is the reference law; with
  `e^b = 2` the two separate rewards pay strictly more than the binary divergence.
* With equal cell masses, increasing the format reward leaves the share of right answers unchanged.
  With `m₁₀ = 0` and `m₁₁, m₀₀ > 0`, it raises that share.
* Two answers with reference weights `1/4`, `3/4`: the law `1/2`, `1/2` attains the binary
  divergence `d(1/2, 1/4)`.
* Four answers: the law with share `1/2` on the right and formatted answer that keeps the reference
  proportions elsewhere attains `d(1/2, 1/10)`.
-/

open Real Filter Topology

open Cslib.MachineLearning.RewardForTheFormat

namespace CSLibExtTest.MachineLearning.RewardForTheFormat

/-! ### The example of four answers -/

-- Four answers: right and formatted, right only, formatted only, neither.
@[nolint docBlame]
private noncomputable def μ₄ : Fin 4 → ℝ := ![1 / 10, 3 / 10, 3 / 10, 3 / 10]

-- The feature: the answer is right.
@[nolint docBlame]
private def c₄ : Fin 4 → Fin 2 := ![1, 1, 0, 0]

-- The feature: the answer has the format.
@[nolint docBlame]
private def f₄ : Fin 4 → Fin 2 := ![1, 0, 1, 0]

-- The table of the example: `1/10` for right and formatted, `3/10` for the three others.
@[nolint docBlame]
private noncomputable def m₄ : Fin 2 → Fin 2 → ℝ := ![![3 / 10, 3 / 10], ![3 / 10, 1 / 10]]

-- The reference weights are nonnegative.
private theorem μ₄_nonneg : ∀ y, 0 ≤ μ₄ y := by
  intro y
  fin_cases y <;> simp [μ₄] <;> norm_num

-- The reference weights sum to one.
private theorem μ₄_sum : ∑ y, μ₄ y = 1 := by
  simp [μ₄, Fin.sum_univ_four]
  norm_num

-- The cell masses of the example.
private theorem cellMass_μ₄ : cellMass μ₄ c₄ f₄ = m₄ := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp only [cellMass, Finset.sum_filter, Fin.sum_univ_four] <;> simp [μ₄, c₄, f₄, m₄]

-- The share of right answers under the tilted policy is the share of the table.
example (a b : ℝ) : ∑ y with c₄ y = 1, tilt μ₄ c₄ f₄ a b y = rightShare m₄ a b := by
  have h := (cellMass_tilt μ₄ μ₄_nonneg μ₄_sum c₄ f₄ a b).2.2.2.2.2.2
  rwa [cellMass_μ₄] at h

-- Without a format reward the share of right answers is `2/5`.
example : rightShare m₄ 0 0 = 2 / 5 := by
  simp [rightShare, m₄]
  norm_num

-- With `e^b = 2` it is `5/14`.
example : rightShare m₄ 0 (log 2) = 5 / 14 := by
  simp [rightShare, m₄, exp_log two_pos]
  norm_num

-- A format reward lowers the share of right answers here, since `3/100 < 9/100`.
example {b b' : ℝ} (h : b < b') : rightShare m₄ 0 b' < rightShare m₄ 0 b :=
  ((rightShare_lt_iff m₄ (by intro i j; fin_cases i <;> fin_cases j <;> simp [m₄] <;> norm_num)
    0 h).2.2.1).2 (by simp [m₄]; norm_num)

-- As the format reward grows the share tends to `1/4`.
example : Tendsto (fun b ↦ rightShare m₄ 0 b) atTop (𝓝 (1 / 4)) := by
  have h := tendsto_rightShare m₄
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [m₄] <;> norm_num)
    (by simp [m₄]; norm_num) 0
  convert h using 2
  simp [m₄]
  norm_num

-- The odds ratio of the example does not move under the rewards `a`, `b`.
example (a b : ℝ) :
    ProbabilityTheory.oddsRatio (cellMass (tilt μ₄ c₄ f₄ a b) c₄ f₄) = 1 / 3 := by
  rw [(cellMass_tilt μ₄ μ₄_nonneg μ₄_sum c₄ f₄ a b).2.2.2.2.2.1, cellMass_μ₄]
  simp [ProbabilityTheory.oddsRatio, m₄]
  norm_num

-- Without rewards the tilted policy is the reference law.
example (y : Fin 4) : tilt μ₄ c₄ f₄ 0 0 y = μ₄ y := by
  simp [tilt, μ₄_sum]

-- With `e^b = 2` the two separate rewards pay strictly more divergence than the binary
-- divergence of the share of answers that are right and formatted.
example :
    let p := tilt μ₄ c₄ f₄ 0 (log 2)
    let E : Finset (Fin 4) := {y | c₄ y = 1 ∧ f₄ y = 1}
    let m := ∑ y ∈ E, μ₄ y
    let s := ∑ y ∈ E, p y
    s * log (s / m) + (1 - s) * log ((1 - s) / (1 - m)) < ∑ y, p y * log (p y / μ₄ y) :=
  binary_lt_kl_tilt μ₄ μ₄_nonneg μ₄_sum c₄ f₄ (by rw [cellMass_μ₄]; simp [m₄])
    (by rw [cellMass_μ₄]; simp [m₄])
    (Or.inr ⟨(log_pos one_lt_two).ne', by rw [cellMass_μ₄]; simp [m₄]⟩)

/-! ### Equal cell masses, and no right answer without the format -/

-- Equal cell masses: the format reward does not change the share of right answers.
example (a : ℝ) {b b' : ℝ} (h : b < b') :
    rightShare ![![1 / 4, 1 / 4], ![1 / 4, 1 / 4]] a b =
      rightShare ![![1 / 4, 1 / 4], ![1 / 4, 1 / 4]] a b' :=
  ((rightShare_lt_iff _ (by intro i j; fin_cases i <;> fin_cases j <;> simp)
    a h).2.1).2 (by simp)

-- For `m₁₀ = 0` and `m₁₁, m₀₀ > 0`, increasing the format reward raises the share of right answers.
example (a : ℝ) {b b' : ℝ} (h : b < b') :
    rightShare ![![1 / 2, 1 / 4], ![0, 1 / 4]] a b <
      rightShare ![![1 / 2, 1 / 4], ![0, 1 / 4]] a b' :=
  (rightShare_lt_iff _ (by intro i j; fin_cases i <;> fin_cases j <;> simp)
    a h).2.2.2.1 (by simp) (by simp) (by simp)

/-! ### Two answers -/

-- On two answers with reference weights `1/4`, `3/4` and `E` the first answer, the law `1/2`,
-- `1/2` has divergence equal to the binary divergence `d(1/2, 1/4)`.
example :
    (1 / 2 : ℝ) * log ((1 / 2) / (1 / 4)) + (1 - 1 / 2) * log ((1 - 1 / 2) / (1 - 1 / 4)) =
      ∑ y : Fin 2, ![1 / 2, 1 / 2] y * log (![1 / 2, 1 / 2] y / ![1 / 4, 3 / 4] y) := by
  have h := (binary_le_kl (Y := Fin 2) ![1 / 2, 1 / 2] ![1 / 4, 3 / 4]
    (by intro y; fin_cases y <;> simp)
    (by intro y; fin_cases y <;> norm_num)
    (by simp; norm_num) (by simp; norm_num)
    (by intro y; fin_cases y <;> simp)
    {0} (by simp) (by simp; norm_num)).2
  simp only [Finset.sum_singleton] at h
  simp only [Matrix.cons_val_zero] at h
  refine h.2 ⟨?_, ?_⟩
  · intro y hy
    rw [Finset.mem_singleton] at hy
    subst hy
    simp
  · intro y hy
    rw [Finset.mem_singleton] at hy
    fin_cases y
    · exact absurd rfl hy
    · simp
      norm_num

-- On four answers, the law that puts the share `1/2` on the right and formatted answer and
-- keeps the reference proportions elsewhere attains the binary divergence `d(1/2, 1/10)`.
example :
    let p : Fin 4 → ℝ := fun y ↦ μ₄ y * (if y ∈ ({0} : Finset (Fin 4)) then (1 / 2) / (1 / 10)
      else (1 - 1 / 2) / (1 - 1 / 10))
    ∑ y, p y = 1 ∧ ∑ y ∈ ({0} : Finset (Fin 4)), p y = 1 / 2 ∧
      ∑ y, p y * log (p y / μ₄ y) =
        1 / 2 * log ((1 / 2) / (1 / 10)) + (1 - 1 / 2) * log ((1 - 1 / 2) / (1 - 1 / 10)) := by
  have hm : ∑ y ∈ ({0} : Finset (Fin 4)), μ₄ y = 1 / 10 := by simp [μ₄]
  have h := binary_attained μ₄ μ₄_nonneg μ₄_sum {0} (by rw [hm]; norm_num)
    (by rw [hm]; norm_num) (t := 1 / 2) (by norm_num) (by norm_num)
  simp only [hm] at h
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩

end CSLibExtTest.MachineLearning.RewardForTheFormat
