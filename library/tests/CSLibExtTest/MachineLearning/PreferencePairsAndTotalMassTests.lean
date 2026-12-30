/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PreferencePairsAndTotalMass

/-!
# Tests for a loss on preference pairs and the total mass of the compared answers

* Three answers with the uniform reference law and one pair: for the DPO loss some positive law
  with the loss of the reference gives the two compared answers together the probability `1/100`;
  rescaling the compared answers by one factor does not change the DPO loss.
* An exact case of the closest law: four answers `a, b, c, d` with reference weights `1/18`,
  `1/144`, `3/16`, `3/4`, the compared answers `a, b, c` and the uniform conditional law on them,
  for instance with `a` preferred in the pair `(a, c)` and rejected in the pair `(b, a)`: the
  divergence of the conditional laws is `log 2`, the compared answers together get `1/7` and the
  least divergence is `log (8/7)`; the answer `a` gets `1/21 < 1/18` although `1/3 > 2/9`.
* A conditional law equal to the conditional reference law: the share of the compared answers does
  not change.
* One pair: the closest law raises the preferred answer for `ρ(w) = 3/4 > 1/2` and lowers it for
  `ρ(w) = 1/4 < 1/2`.
-/

open Cslib.MachineLearning.PreferencePairsAndTotalMass

namespace CSLibExtTest.MachineLearning.PreferencePairsAndTotalMass

/-! ### Three answers and one pair -/

-- The uniform reference law on three answers.
@[nolint docBlame]
private noncomputable def μ₃ : Fin 3 → ℝ := fun _ ↦ 1 / 3

-- One pair: the answer `0` is preferred to the answer `1`.
@[nolint docBlame]
private def w₁ : Fin 1 → Fin 3 := fun _ ↦ 0

-- The rejected answer of the pair.
@[nolint docBlame]
private def l₁ : Fin 1 → Fin 3 := fun _ ↦ 1

-- The compared answers are `0` and `1`.
private theorem compared₁ : compared w₁ l₁ = {0, 1} := by decide

-- The DPO loss of a pair, for a scale `β`.
@[nolint docBlame]
private noncomputable def dpo (β : ℝ) (u : ℝ) : ℝ := -Real.log (1 / (1 + Real.exp (-(β * u))))

-- For the DPO loss, some policy with the same loss as the reference law gives the two compared
-- answers together the probability `1/100`.
example (β : ℝ) : ∃ π' : Fin 3 → ℝ, (∀ y, 0 < π' y) ∧ ∑ y, π' y = 1 ∧
    π' 0 + π' 1 = 1 / 100 ∧ pairLoss (dpo β) μ₃ w₁ l₁ π' = pairLoss (dpo β) μ₃ w₁ l₁ μ₃ := by
  obtain ⟨π', hpos, h1, hC, hL, -, -⟩ := exists_pairLoss_eq_of_mass (dpo β)
    (μ := μ₃) (fun _ ↦ by norm_num [μ₃]) w₁ l₁ (by rw [compared₁]; simp)
    (by rw [compared₁]; decide) (π := μ₃) (fun _ ↦ by norm_num [μ₃])
    (by simp [μ₃]) (ε := 1 / 100) (by norm_num) (by norm_num)
  rw [compared₁, Finset.sum_pair (by decide)] at hC
  exact ⟨π', hpos, h1, hC, hL⟩

-- Rescaling the two compared answers by the same factor does not change the DPO loss.
example (β : ℝ) :
    pairLoss (dpo β) μ₃ w₁ l₁ (fun y ↦ (if y = 2 then 3 else 1 / 2) * μ₃ y) =
      pairLoss (dpo β) μ₃ w₁ l₁ μ₃ :=
  pairLoss_mul (dpo β) (fun _ ↦ by norm_num [μ₃]) w₁ l₁ (fun _ ↦ by norm_num [μ₃])
    (fun y ↦ by split_ifs <;> norm_num) (fun _ ↦ by simp [w₁, l₁])

/-! ### An exact case of the closest policy -/

-- Four answers; the first three are compared.
@[nolint docBlame]
private noncomputable def μ₄ : Fin 4 → ℝ := ![1 / 18, 1 / 144, 3 / 16, 3 / 4]

-- The uniform conditional law on the three compared answers.
@[nolint docBlame]
private noncomputable def ρ₄ : Fin 4 → ℝ := ![1 / 3, 1 / 3, 1 / 3, 0]

-- The compared answers.
@[nolint docBlame]
private def C₄ : Finset (Fin 4) := {0, 1, 2}

-- The reference mass of the compared answers is `1/4`.
private theorem mass₄ : ∑ y ∈ C₄, μ₄ y = 1 / 4 := by
  simp [C₄, μ₄]
  norm_num

-- The divergence of the conditional laws is `log 2`.
private theorem K₄ : ∑ y ∈ C₄, ρ₄ y * Real.log (ρ₄ y / (μ₄ y / ∑ y ∈ C₄, μ₄ y)) = Real.log 2 := by
  rw [mass₄]
  simp only [C₄, Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
    Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)]
  simp only [ρ₄, μ₄, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [← mul_add, ← mul_add, ← Real.log_mul (by norm_num) (by norm_num),
    ← Real.log_mul (by norm_num) (by norm_num)]
  rw [show (1 / 3 / (1 / 18 / (1 / 4)) * (1 / 3 / (1 / 144 / (1 / 4)) *
      (1 / 3 / (3 / 16 / (1 / 4)))) : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
  push_cast
  ring

-- The closest policy gives the compared answers together the probability `1/7`, divergence
-- `log (8/7)`, and gives the answer `0` the probability `1/21 < 1/18`, although
-- `ρ(0) = 1/3 > 2/9`, its conditional reference probability.
example :
    let m := ∑ y ∈ C₄, μ₄ y
    let K := ∑ y ∈ C₄, ρ₄ y * Real.log (ρ₄ y / (μ₄ y / m))
    let ε := m * Real.exp (-K) / (m * Real.exp (-K) + 1 - m)
    ε = 1 / 7 ∧ -Real.log (m * Real.exp (-K) + 1 - m) = Real.log (8 / 7) ∧
      ε * ρ₄ 0 = 1 / 21 ∧ ε * ρ₄ 0 < μ₄ 0 ∧ μ₄ 0 / m < ρ₄ 0 := by
  intro m K ε
  have hm : m = 1 / 4 := mass₄
  have hK : K = Real.log 2 := K₄
  have he : Real.exp (-K) = 1 / 2 := by
    rw [hK, Real.exp_neg, Real.exp_log two_pos]
    norm_num
  have hε : ε = 1 / 7 := by
    change m * Real.exp (-K) / (m * Real.exp (-K) + 1 - m) = 1 / 7
    rw [he, hm]
    norm_num
  refine ⟨hε, ?_, ?_, ?_, ?_⟩
  · rw [he, hm, ← Real.log_inv]
    norm_num
  · rw [hε]
    simp [ρ₄]
    norm_num
  · rw [hε]
    simp [ρ₄, μ₄]
    norm_num
  · rw [hm]
    simp [ρ₄, μ₄]
    norm_num

-- The least divergence `log (8/7)` is that of the closest policy of the theorem.
example :
    let m := ∑ y ∈ C₄, μ₄ y
    let K := ∑ y ∈ C₄, ρ₄ y * Real.log (ρ₄ y / (μ₄ y / m))
    let ε := m * Real.exp (-K) / (m * Real.exp (-K) + 1 - m)
    let π₀ : Fin 4 → ℝ := fun y ↦ if y ∈ C₄ then ε * ρ₄ y else (1 - ε) * (μ₄ y / (1 - m))
    ∑ y, π₀ y * Real.log (π₀ y / μ₄ y) = -Real.log (m * Real.exp (-K) + 1 - m) :=
  (kl_ge_of_condLaw (μ := μ₄) (by intro y; fin_cases y <;> simp [μ₄])
    (by simp [μ₄, Fin.sum_univ_four]; norm_num) C₄ (by simp [C₄]) (by decide)
    (ρ := ρ₄) (by intro y; fin_cases y <;> simp [ρ₄])
    (by simp [C₄, ρ₄]; norm_num)).2.2.2.2.2.1

/-! ### A conditional law equal to the reference -/

-- When `ρ` is the conditional reference law on `C`, the share of `C` does not change.
example :
    let C : Finset (Fin 3) := {0, 1}
    let m := ∑ y ∈ C, μ₃ y
    let K := ∑ y ∈ C, (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) y *
      Real.log ((![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) y / (μ₃ y / m))
    m * Real.exp (-K) / (m * Real.exp (-K) + 1 - m) = m := by
  have h := kl_ge_of_condLaw (μ := μ₃) (fun _ ↦ by norm_num [μ₃])
    (by simp [μ₃]) {0, 1} (by simp) (by decide)
    (ρ := ![1 / 2, 1 / 2, 0]) (by intro y; fin_cases y <;> simp)
    (by simp; norm_num)
  refine h.2.2.2.2.2.2.2.2.2 fun y hy ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl <;> simp [μ₃] <;> norm_num

/-! ### One pair -/

-- With one pair, the closest policy raises the preferred answer when `ρ(w) = 3/4 > 1/2`.
example :
    let C : Finset (Fin 3) := {0, 1}
    let ρ : Fin 3 → ℝ := ![3 / 4, 1 / 4, 0]
    let m := ∑ y ∈ C, μ₃ y
    let K := ∑ y ∈ C, ρ y * Real.log (ρ y / (μ₃ y / m))
    let ε := m * Real.exp (-K) / (m * Real.exp (-K) + 1 - m)
    let π₀ : Fin 3 → ℝ := fun y ↦ if y ∈ C then ε * ρ y else (1 - ε) * (μ₃ y / (1 - m))
    μ₃ 0 < π₀ 0 := by
  have h := closest_preferred_of_one_pair (μ := μ₃) (fun _ ↦ by norm_num [μ₃])
    (by simp [μ₃]) (w := 0) (l := 1) (by decide) (by decide)
    (ρ := ![3 / 4, 1 / 4, 0]) (by intro y; fin_cases y <;> norm_num) (by norm_num)
  refine h.1.2 ?_
  simp [μ₃]
  norm_num

-- With one pair, the closest policy lowers the preferred answer when `ρ(w) = 1/4 < 1/2`.
example :
    let C : Finset (Fin 3) := {0, 1}
    let ρ : Fin 3 → ℝ := ![1 / 4, 3 / 4, 0]
    let m := ∑ y ∈ C, μ₃ y
    let K := ∑ y ∈ C, ρ y * Real.log (ρ y / (μ₃ y / m))
    let ε := m * Real.exp (-K) / (m * Real.exp (-K) + 1 - m)
    let π₀ : Fin 3 → ℝ := fun y ↦ if y ∈ C then ε * ρ y else (1 - ε) * (μ₃ y / (1 - m))
    π₀ 0 < μ₃ 0 := by
  have h := closest_preferred_of_one_pair (μ := μ₃) (fun _ ↦ by norm_num [μ₃])
    (by simp [μ₃]) (w := 0) (l := 1) (by decide) (by decide)
    (ρ := ![1 / 4, 3 / 4, 0]) (by intro y; fin_cases y <;> norm_num) (by norm_num)
  refine h.2.2.2 ?_
  simp [μ₃]
  norm_num

end CSLibExtTest.MachineLearning.PreferencePairsAndTotalMass
