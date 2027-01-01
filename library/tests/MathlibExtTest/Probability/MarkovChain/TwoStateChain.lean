/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.TwoStateChain
public import MathlibExt.Probability.MarkovChain.TwoStateStationaryMass
import Mathlib.Tactic

/-!
# Tests for the two-state chain

A chain that corrects with probability `c = 1/5` and spoils with probability `w = 1/10`, started
right with probability `p₀ = 4/5`. Every hypothesis of the theorems is proved.

* After one step the probability of the second state is `19/25`, and it never rises: the limit
  `2/3` is below `4/5`. Started from the first state, it rises at every step.
* With changes made only with probability `d = 9/10` from the first state and `a = 1/10` from the
  second, the limit is `18/19 > 2/3`; with fresh draws right with probability `q = 1/2` it is
  `9/10 < 18/19`.
* The rows of the powers converge to `(1/3, 2/3)`, and the theorem on the stationary mass of a
  two-state chain then gives the same value `2/3`.
* The edges: with `c + w = 0` nothing changes, with `c + w = 1` the limit is reached in one step,
  and with `c + w = 2` the states are swapped. Fresh draws that are never right (`q = 0`) have the
  limit `0`, and those that are always right (`q = 1`) the limit `1`. A checker with `a = 0`
  leads to the limit `1`, and one with `d = 0` to the limit `0`.
-/

open Filter Topology MathlibExt.Probability.TwoStateChain
open StochasticMatrix (Distribution)

namespace MathlibExtTest.TwoStateChain

-- A two-state stochastic matrix with cross probabilities `x` (first to second) and `y`.
private noncomputable def chain (x y : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y)
    (hy1 : y ≤ 1) : StochasticMatrix 1 where
  prob := ![![1 - x, x], ![y, 1 - y]]
  nonneg := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp <;> linarith
  row_sum := fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_two]

-- Revision: `c = 1/5`, `w = 1/10`.
private noncomputable def P : StochasticMatrix 1 :=
  chain (1 / 5) (1 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

-- Revising only flagged answers: `d c = 9/50`, `a w = 1/100`.
private noncomputable def Q : StochasticMatrix 1 :=
  chain (9 / 10 * (1 / 5)) (1 / 10 * (1 / 10)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

-- Fresh draws for flagged answers: `d q = 9/20`, `a (1 - q) = 1/20`.
private noncomputable def R : StochasticMatrix 1 :=
  chain (9 / 10 * (1 / 2)) (1 / 10 * (1 - 1 / 2)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

-- The initial law: right with probability `4/5`.
private noncomputable def μ : Distribution 1 where
  val := ![1 / 5, 4 / 5]
  nonneg := fun i ↦ by fin_cases i <;> norm_num
  sum_one := by simp [Fin.sum_univ_two]; norm_num

-- The initial law concentrated on the first state.
private noncomputable def δ₀ : Distribution 1 where
  val := ![1, 0]
  nonneg := fun i ↦ by fin_cases i <;> simp
  sum_one := by simp [Fin.sum_univ_two]

private theorem P01 : P.prob 0 1 = 1 / 5 := rfl
private theorem P10 : P.prob 1 0 = 1 / 10 := rfl

-- After one step the probability of the second state is `19/25`.
example : ∑ i, μ.val i * P.matPow 1 i 1 = 19 / 25 := by
  have h := (sum_mul_matPow_two_state P μ P01 P10 fun _ ↦ rfl).1 0
  have h0 : ∑ i, μ.val i * P.matPow 0 i 1 = 4 / 5 := by
    simp [StochasticMatrix.matPow, μ]
  rw [h, h0]; norm_num

-- The limit is `2/3`, below the initial `4/5`, and no step raises the probability.
example : Tendsto (fun t ↦ ∑ i, μ.val i * P.matPow t i 1) atTop (𝓝 (2 / 3)) ∧
    (2 : ℝ) / 3 < 4 / 5 ∧
    ∀ t, ∑ i, μ.val i * P.matPow (t + 1) i 1 ≤ ∑ i, μ.val i * P.matPow t i 1 := by
  have h := sum_mul_matPow_two_state P μ P01 P10 fun _ ↦ rfl
  refine ⟨?_, by norm_num, h.2.2.2.2.2 (by norm_num) (by simp [μ]; norm_num)⟩
  have hl := h.2.2.1 (by norm_num) (by norm_num)
  norm_num at hl
  exact hl

-- Started from the first state, every step raises the probability of the second.
example : ∀ t, ∑ i, δ₀.val i * P.matPow t i 1 < ∑ i, δ₀.val i * P.matPow (t + 1) i 1 :=
  (sum_mul_matPow_two_state P δ₀ P01 P10 fun _ ↦ rfl).2.2.2.2.1 (by norm_num)
    (by simp [δ₀])

-- With the checker `d = 9/10`, `a = 1/10`: the limit is `18/19`, above `2/3`; with fresh draws
-- right with probability `1/2` the limit is `9/10`, below `18/19`.
example : Tendsto (fun t ↦ ∑ i, μ.val i * Q.matPow t i 1) atTop (𝓝 (18 / 19)) ∧
    (2 : ℝ) / 3 < 18 / 19 ∧
    Tendsto (fun t ↦ ∑ i, μ.val i * R.matPow t i 1) atTop (𝓝 (9 / 10)) ∧
    (9 : ℝ) / 10 < 18 / 19 := by
  have h := tendsto_sum_mul_matPow_thinned (c := 1 / 5) (w := 1 / 10) (d := 9 / 10)
    (a := 1 / 10) Q μ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) rfl rfl
  obtain ⟨hQ, hcmp, -, hR⟩ := h
  obtain ⟨hRl, hRcmp⟩ := hR R (1 / 2) (by norm_num) (by norm_num) rfl rfl
  have e1 : (9 / 10 * (1 / 5) / (9 / 10 * (1 / 5) + 1 / 10 * (1 / 10)) : ℝ) = 18 / 19 := by
    norm_num
  have e2 : (1 / 5 / (1 / 5 + 1 / 10) : ℝ) = 2 / 3 := by norm_num
  have e3 : (9 / 10 * (1 / 2) / (9 / 10 * (1 / 2) + 1 / 10 * (1 - 1 / 2)) : ℝ) = 9 / 10 := by
    norm_num
  rw [e1] at hQ hcmp hRcmp
  rw [e2] at hcmp
  rw [e3] at hRl hRcmp
  exact ⟨hQ, hcmp.2 (by norm_num), hRl, hRcmp.2 (by norm_num)⟩

-- The rows of the powers converge to `(1/3, 2/3)`; the theorem on the stationary mass of a
-- two-state chain then gives the second mass `2/3` again.
example : (1 : ℝ) / 5 / (1 / 5 + 1 / 10) = 2 / 3 := by
  -- The limit law.
  let u : Distribution 1 :=
    { val := ![1 / 3, 2 / 3]
      nonneg := fun i ↦ by fin_cases i <;> norm_num
      sum_one := by simp [Fin.sum_univ_two]; norm_num }
  -- The point mass at a state.
  let e : Fin 2 → Distribution 1 := fun i ↦
    { val := fun j ↦ if j = i then 1 else 0
      nonneg := fun j ↦ by split_ifs <;> norm_num
      sum_one := by simp }
  have hrow : ∀ i j, Tendsto (fun t ↦ P.matPow t i j) atTop (𝓝 (u.val j)) := by
    intro i j
    have h1 : Tendsto (fun t ↦ P.matPow t i 1) atTop (𝓝 (2 / 3)) := by
      have hl := (sum_mul_matPow_two_state P (e i) P01 P10 fun _ ↦ rfl).2.2.1 (by norm_num)
        (by norm_num)
      norm_num at hl
      simpa [e] using hl
    fin_cases j
    · show Tendsto (fun t ↦ P.matPow t i 0) atTop (𝓝 (u.val 0))
      have h0 : (fun t ↦ P.matPow t i 0) = fun t ↦ 1 - P.matPow t i 1 := by
        funext t
        have := P.matPow_row_sum t i
        rw [Fin.sum_univ_two] at this
        linarith
      rw [h0]
      have := h1.const_sub 1
      norm_num at this ⊢
      exact this
    · show Tendsto (fun t ↦ P.matPow t i 1) atTop (𝓝 (u.val 1))
      simpa [u] using h1
  have h := (P.second_mass_of_tendsto_rows hrow).2
  simp only [P01, P10] at h
  rw [← h]
  simp [u]

-- With `c + w = 0` nothing changes.
example (t : ℕ) :
    ∑ i, μ.val i * (chain 0 0 le_rfl zero_le_one le_rfl zero_le_one).matPow (t + 1) i 1 =
      ∑ i, μ.val i * (chain 0 0 le_rfl zero_le_one le_rfl zero_le_one).matPow t i 1 := by
  have h := (sum_mul_matPow_two_state (c := 0) (w := 0)
    (chain 0 0 le_rfl zero_le_one le_rfl zero_le_one) μ rfl rfl fun _ ↦ rfl).1 t
  rw [h]; ring

-- With `c = 1/5` and `w = 4/5` the probability of the second state is `1/5` from the first step on.
example (t : ℕ) :
    ∑ i, μ.val i * (chain (1 / 5) (4 / 5) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).matPow (t + 1) i 1 = 1 / 5 := by
  have h := (sum_mul_matPow_two_state (c := 1 / 5) (w := 4 / 5) (chain (1 / 5) (4 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)) μ rfl rfl fun _ ↦ rfl).1 t
  rw [h]; ring

-- With `c = w = 1` the two states are swapped at every step.
example (t : ℕ) :
    ∑ i, μ.val i * (chain 1 1 zero_le_one le_rfl zero_le_one le_rfl).matPow (t + 1) i 1 =
      1 - ∑ i, μ.val i * (chain 1 1 zero_le_one le_rfl zero_le_one le_rfl).matPow t i 1 := by
  have h := (sum_mul_matPow_two_state (c := 1) (w := 1)
    (chain 1 1 zero_le_one le_rfl zero_le_one le_rfl) μ rfl rfl fun _ ↦ rfl).1 t
  rw [h]; ring

-- Fresh draws that are never right, `q = 0`, or always right, `q = 1`, with the checker above.
example :
    Tendsto (fun t ↦ ∑ i, μ.val i * (chain (9 / 10 * 0) (1 / 10 * (1 - 0)) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).matPow t i 1) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ ∑ i, μ.val i * (chain (9 / 10 * 1) (1 / 10 * (1 - 1)) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).matPow t i 1) atTop (𝓝 1) := by
  have h := (tendsto_sum_mul_matPow_thinned (c := 1 / 5) (w := 1 / 10) (d := 9 / 10)
    (a := 1 / 10) Q μ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) rfl rfl).2.2.2
  have h0 := (h (chain (9 / 10 * 0) (1 / 10 * (1 - 0)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)) 0 (by norm_num) (by norm_num) rfl rfl).1
  have h1 := (h (chain (9 / 10 * 1) (1 / 10 * (1 - 1)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)) 1 (by norm_num) (by norm_num) rfl rfl).1
  have e0 : (9 / 10 * 0 / (9 / 10 * 0 + 1 / 10 * (1 - 0)) : ℝ) = 0 := by norm_num
  have e1 : (9 / 10 * 1 / (9 / 10 * 1 + 1 / 10 * (1 - 1)) : ℝ) = 1 := by norm_num
  rw [e0] at h0
  rw [e1] at h1
  exact ⟨h0, h1⟩

-- A checker that never flags a right answer, `a = 0`, or never a wrong one, `d = 0`.
example :
    Tendsto (fun t ↦ ∑ i, μ.val i * (chain (9 / 10 * (1 / 5)) (0 * (1 / 10)) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).matPow t i 1) atTop (𝓝 1) ∧
    Tendsto (fun t ↦ ∑ i, μ.val i * (chain (0 * (1 / 5)) (1 / 10 * (1 / 10)) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).matPow t i 1) atTop (𝓝 0) := by
  have h1 := (tendsto_sum_mul_matPow_thinned (c := 1 / 5) (w := 1 / 10) (d := 9 / 10) (a := 0)
    (chain (9 / 10 * (1 / 5)) (0 * (1 / 10)) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)) μ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) rfl rfl).1
  have h0 := (tendsto_sum_mul_matPow_thinned (c := 1 / 5) (w := 1 / 10) (d := 0) (a := 1 / 10)
    (chain (0 * (1 / 5)) (1 / 10 * (1 / 10)) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)) μ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) rfl rfl).1
  have e1 : (9 / 10 * (1 / 5) / (9 / 10 * (1 / 5) + 0 * (1 / 10)) : ℝ) = 1 := by norm_num
  have e0 : (0 * (1 / 5) / (0 * (1 / 5) + 1 / 10 * (1 / 10)) : ℝ) = 0 := by norm_num
  rw [e1] at h1
  rw [e0] at h0
  exact ⟨h1, h0⟩

end MathlibExtTest.TwoStateChain
