/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.EmpiricalValueIteration

/-!
# Tests for value iteration with sampled updates

* One state: every draw is that state, so the sampled update is the exact Bellman update, and
  `dist_optimalValue_approximateValueIteration_le` with error `0` gives `γ^k ‖V* - V₀‖∞` for
  every outcome.
* The initial error is needed: one state, one action, reward `1`, `γ = 1/2` and `V₀ = 0` give
  `V* = 2` and `V₁ = 1`, an error `1 = γ ‖V* - V₀‖∞` after one iteration, more than `γ¹ = 1/2`.
* `K = 0`: the bound of the first theorem holds with probability `1`.
* Two states, one action, rows `(1/2, 1/2)` and rewards `(1, 0)`, `γ = 1/2`, `B = 2`: the optimal
  value is `(3/2, 1/2)`, and `K = 4` iterations with `m = 40` draws (`320` draws in all) give
  `‖V* - V₄‖∞ ≤ 1` with probability at least `1/2`, from the second theorem.
-/

open Finset MeasureTheory ProbabilityTheory Cslib.Algorithms.Lean.MarkovDecision

namespace CSLibExtTest.Algorithms.Lean.MDP.EmpiricalValueIteration

/-! ### One state: the sampled update is exact -/

/-- With one state, the iterates are exact value iterates for every outcome. -/
example {A Ω : Type} [Fintype A] [Nonempty A] {M : MDP Unit A ℝ} (hM : M.Stochastic) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {m : ℕ} (hm : 0 < m) (Y : ℕ → Unit → A → Fin m → Ω → Unit)
    (V : ℕ → Ω → Unit → ℝ) (V₀ : Unit → ℝ) (hV0 : ∀ ω, V 0 ω = V₀)
    (hstep : ∀ k ω s, V (k + 1) ω s = univ.sup' univ_nonempty
      (fun a ↦ M.reward s a + γ * ((1 / m : ℝ) * ∑ j, V k ω (Y k s a j ω)))) (ω : Ω) (k : ℕ) :
    dist (optimalValue M γ hM hγ0 hγ1) (V k ω) ≤
      γ ^ k * dist (optimalValue M γ hM hγ0 hγ1) V₀ := by
  have hp : ∀ a, M.prob () a () = 1 := fun a ↦ by simpa using hM.2 () a
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hexact : ∀ n, dist (bellman M γ (V n ω)) (V (n + 1) ω) ≤ 0 := fun n ↦ by
    rw [dist_le_zero]
    funext s
    rw [hstep]
    have h1 : ∀ a, (1 / m : ℝ) * ∑ j, V n ω (Y n s a j ω) = ∑ y, M.prob s a y * V n ω y := by
      intro a
      have e : ∀ j, V n ω (Y n s a j ω) = V n ω s := fun j ↦ by
        rw [Subsingleton.elim (Y n s a j ω) s]
      simp only [e, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Fintype.univ_unit,
        sum_singleton, hp, one_mul]
      field_simp
    simp only [h1]
    rfl
  have h := dist_optimalValue_approximateValueIteration_le hM hγ0 hγ1 hexact k
  rw [hV0] at h
  simpa using h

/-- One state, one action, reward `1`. -/
noncomputable def M₁ : MDP Unit Unit ℝ := ⟨fun _ _ ↦ 1, fun _ _ _ ↦ 1⟩

theorem M₁_stochastic : M₁.Stochastic := ⟨fun _ _ _ ↦ zero_le_one, fun _ _ ↦ by simp [M₁]⟩

theorem optimalValue_M₁ :
    optimalValue M₁ (1 / 2) M₁_stochastic (by norm_num) (by norm_num) = fun _ ↦ 2 := by
  refine (eq_optimalValue_of_bellman_eq M₁_stochastic (by norm_num) (by norm_num) ?_).symm
  funext s
  simp [bellman, qValue, M₁]
  norm_num

/-- With `V₀ = 0`, the error after one iteration is `1 = γ ‖V* - V₀‖∞`, for every outcome and
every `m`: an initial-error term `γ^k` without the factor `‖V* - V₀‖∞` would give `1/2`. -/
example {Ω : Type} {m : ℕ} (Y : ℕ → Unit → Unit → Fin m → Ω → Unit) (V : ℕ → Ω → Unit → ℝ)
    (hV0 : ∀ ω, V 0 ω = 0)
    (hstep : ∀ k ω s, V (k + 1) ω s = univ.sup' univ_nonempty
      (fun a ↦ M₁.reward s a + 1 / 2 * ((1 / m : ℝ) * ∑ j, V k ω (Y k s a j ω)))) (ω : Ω) :
    optimalValue M₁ (1 / 2) M₁_stochastic (by norm_num) (by norm_num) () - V 1 ω () =
      1 / 2 * (optimalValue M₁ (1 / 2) M₁_stochastic (by norm_num) (by norm_num) () - V 0 ω ()) ∧
    optimalValue M₁ (1 / 2) M₁_stochastic (by norm_num) (by norm_num) () - V 1 ω () = 1 := by
  rw [optimalValue_M₁, hstep, hV0]
  simp [M₁]
  norm_num

/-! ### No iteration -/

/-- With `K = 0` the bound holds with probability `1`. -/
example {S A Ω : Type} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : MDP S A ℝ} (hM : M.Stochastic) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {B : ℝ}
    (hr : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ (1 - γ) * B) {V₀ : S → ℝ}
    (hV₀ : ∀ s, 0 ≤ V₀ s ∧ V₀ s ≤ B) {m : ℕ} (Y : ℕ → S → A → Fin m → Ω → S)
    (hY : ∀ k s a j, Measurable (Y k s a j))
    (hlaw : ∀ k s a j y, μ.real (Y k s a j ⁻¹' {y}) = M.prob s a y)
    (hiid : ∀ k s a, iIndepFun (Y k s a) μ)
    (hfresh : ∀ k s a, IndepFun (fun ω j ↦ Y k s a j ω)
      (fun ω (i : Fin k) s' a' j ↦ Y i s' a' j ω) μ)
    (V : ℕ → Ω → S → ℝ) (hV0 : ∀ ω, V 0 ω = V₀)
    (hstep : ∀ k ω s, V (k + 1) ω s = univ.sup' univ_nonempty
      (fun a ↦ M.reward s a + γ * ((1 / m : ℝ) * ∑ j, V k ω (Y k s a j ω)))) :
    1 ≤ μ.real {ω | dist (optimalValue M γ hM hγ0 hγ1) (V 0 ω) ≤
      dist (optimalValue M γ hM hγ0 hγ1) V₀} := by
  have h := empiricalValueIteration_bound hM hγ0 hγ1 hr hV₀ Y hY hlaw hiid hfresh V hV0 hstep 0
    le_rfl
  simp only [CharP.cast_eq_zero, mul_zero, zero_mul, sub_zero, nonpos_iff_eq_zero,
    forall_eq, pow_zero, one_mul, sub_self, add_zero] at h
  exact h.trans (measureReal_mono fun ω hω ↦ hω.1.1)

/-! ### Two states with exact numbers -/

/-- Two states, one action, rows `(1/2, 1/2)`, reward `1` in state `0`. -/
noncomputable def M₂ : MDP (Fin 2) Unit ℝ :=
  ⟨fun s _ ↦ if s = 0 then 1 else 0, fun _ _ _ ↦ 1 / 2⟩

theorem M₂_stochastic : M₂.Stochastic :=
  ⟨fun _ _ _ ↦ by norm_num [M₂], fun _ _ ↦ by norm_num [M₂, Fin.sum_univ_two]⟩

theorem optimalValue_M₂ :
    optimalValue M₂ (1 / 2) M₂_stochastic (by norm_num) (by norm_num) = ![3 / 2, 1 / 2] := by
  refine (eq_optimalValue_of_bellman_eq M₂_stochastic (by norm_num) (by norm_num) ?_).symm
  funext s
  have : bellman M₂ (1 / 2) ![3 / 2, 1 / 2] s = qValue M₂ (1 / 2) ![3 / 2, 1 / 2] s () :=
    le_antisymm (sup'_le _ _ fun _ _ ↦ le_of_eq rfl)
      (le_sup' (qValue M₂ (1 / 2) ![3 / 2, 1 / 2] s) (mem_univ ()))
  rw [this]
  fin_cases s <;> norm_num [qValue, M₂, Fin.sum_univ_two]

/-- With `γ = 1/2` and `B = 2` (rewards in `[0, 1]`), `K = 4` iterations of `m = 40` draws per
pair give `‖V* - V₄‖∞ ≤ 1` with probability at least `1/2`. -/
example {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Y : ℕ → Fin 2 → Unit → Fin 40 → Ω → Fin 2) (hY : ∀ k s a j, Measurable (Y k s a j))
    (hlaw : ∀ k s a j y, μ.real (Y k s a j ⁻¹' {y}) = M₂.prob s a y)
    (hiid : ∀ k s a, iIndepFun (Y k s a) μ)
    (hfresh : ∀ k s a, IndepFun (fun ω j ↦ Y k s a j ω)
      (fun ω (i : Fin k) s' a' j ↦ Y i s' a' j ω) μ)
    (V : ℕ → Ω → Fin 2 → ℝ) (hV0 : ∀ ω, V 0 ω = 0)
    (hstep : ∀ k ω s, V (k + 1) ω s = univ.sup' univ_nonempty
      (fun a ↦ M₂.reward s a + 1 / 2 * ((1 / (40 : ℕ) : ℝ) * ∑ j, V k ω (Y k s a j ω)))) :
    1 / 2 ≤ μ.real {ω | dist (![3 / 2, 1 / 2] : Fin 2 → ℝ) (V 4 ω) ≤ 1} := by
  have he1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hlog4 : Real.log (2 * 2 / 1) ≤ (1 - 1 / 2) * (4 : ℕ) := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    norm_num [this]
    nlinarith
  have hlog32 : 2 * (1 / 2 : ℝ) ^ 2 * 2 ^ 2 * Real.log (2 * (4 : ℕ) * Fintype.card (Fin 2) *
      Fintype.card Unit / (1 / 2)) ≤ (40 : ℕ) * 1 ^ 2 * (1 - 1 / 2) ^ 2 := by
    have e : (2 * ((4 : ℕ) : ℝ) * Fintype.card (Fin 2) * Fintype.card Unit / (1 / 2)) = 32 := by
      simp
      norm_num
    rw [e]
    have hl : Real.log 32 ≤ 5 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      calc (32 : ℝ) = 2 ^ 5 := by norm_num
        _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) he1 5
    norm_num
    linarith
  have h := empiricalValueIteration_sampleSize M₂_stochastic (by norm_num) (by norm_num)
    (B := 2) (by norm_num) (fun s a ↦ by fin_cases s <;> norm_num [M₂])
    (V₀ := 0) (fun _ ↦ by norm_num) (by norm_num) Y hY hlaw hiid hfresh V hV0 hstep
    (η := 1) (δ := 1 / 2) (by norm_num) (by norm_num) hlog4 hlog32
  rw [optimalValue_M₂] at h
  norm_num at h
  exact h.trans (measureReal_mono fun ω hω ↦ hω.1)

end CSLibExtTest.Algorithms.Lean.MDP.EmpiricalValueIteration
