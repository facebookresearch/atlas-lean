/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.SoftPlanningFastRate

/-!
# Tests for fast planning under entropy regularization

* One state: the optimal value is `λ log ∑ a, exp (r(a) / λ) / (1 - γ)`, and the loss of a policy
  is `λ KL(π ‖ π*) / (1 - γ)`.
* The rate for given numbers: with `γ = 1/2`, `λ = 1` and an optimal value in `[0, 1]`, the
  empirical soft-max policy loses more than `log (2 |S| |A| / δ) / (2n)` with probability at most
  `δ`.
* The range of the optimal value: with rewards in `[r₁, r₂]`, it lies in
  `[r₁ / (1 - γ), (r₂ + λ log |A|) / (1 - γ)]`.
* Two states and two actions with rewards in `[0, 1]`, `γ = 1/2` and `λ = 1`: the empirical
  soft-max policy loses more than `2 (1 + log 2)² log (8 / δ) / n` with probability at most `δ`.
-/

open Finset MeasureTheory ProbabilityTheory
open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex
open Cslib.Algorithms.Lean.MarkovDecision.Simplex.SoftPlanning

namespace CSLibExtTest.Algorithms.Lean.MDP.SoftPlanningFastRate

variable {A : Type*} [Fintype A] [Nonempty A]

/-- **One state: the optimal value.** With a single state, the entropy-regularized optimal value
is `λ log ∑ a, exp (r(a) / λ) / (1 - γ)`. -/
theorem one_state_softValue (M : MDP Unit A ℝ) {γ τ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hτ : 0 < τ) :
    softValue M γ τ hM hγ0 hγ1 hτ () =
      τ * Real.logSumExp (fun a => M.reward () a / τ) / (1 - γ) := by
  set W : Unit → ℝ := fun _ => τ * Real.logSumExp (fun a => M.reward () a / τ) / (1 - γ)
    with hW
  have hfix : Function.IsFixedPt (softBellman M γ τ) W := by
    funext s
    have hP : ∀ a, M.prob () a () = 1 := fun a => by
      have := hM.2 () a
      rwa [Fintype.sum_unique, PUnit.default_eq_unit] at this
    have hq : (fun a => qValue M γ W s a / τ) =
        fun a => M.reward () a / τ + γ * W () / τ := by
      funext a
      rw [qValue, Fintype.sum_unique, PUnit.default_eq_unit, hP, one_mul, add_div]
    change τ * Real.logSumExp (fun a => qValue M γ W s a / τ) = W s
    rw [hq, Real.logSumExp_add_const]
    have hc : (1 - γ) ≠ 0 := by linarith
    simp only [hW]
    field_simp
    ring
  have h := ContractingWith.fixedPoint_unique (softBellman_contracting hM hγ0 hγ1 hτ) hfix
  unfold softValue
  rw [← h]

/-- **One state: the loss of a policy.** With a single state, the loss of a policy `π` is
`λ KL(π ‖ π*) / (1 - γ)`. -/
theorem one_state_loss (M : MDP Unit A ℝ) {γ τ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hτ : 0 < τ) (π : StochasticPolicy Unit A) :
    softValue M γ τ hM hγ0 hγ1 hτ () - softPolicyValue M γ τ hM hγ0 hγ1 π () =
      τ / (1 - γ) * ∑ a, π.prob () a *
        Real.log (π.prob () a / (softmaxPolicy (softQ M γ τ hM hγ0 hγ1 hτ) τ).prob () a) := by
  rw [(soft_planning_loss hM hγ0 hγ1 hτ ()).1 π, Fintype.sum_unique, PUnit.default_eq_unit]
  have hd : occupancy hM hγ0 hγ1 π () () = 1 := by
    have := sum_occupancy hM hγ0 hγ1 π ()
    rwa [Fintype.sum_unique] at this
  rw [hd, one_mul]

/-- **The rate for given numbers.** With `γ = 1/2`, `λ = 1` and an optimal value with values in
`[0, 1]`, the soft-max policy of the empirical process loses more than
`log (2 |S| |A| / δ) / (2n)` at some state with probability at most `δ`. -/
theorem rate_example {S : Type*} [Fintype S] [DecidableEq S] (M : MDP S A ℝ) (hM : M.Stochastic)
    {n : ℕ} (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (X : S → A → Fin n → Ω → S) (hX : ∀ s a j, Measurable (X s a j))
    (hI : ∀ s a, iIndepFun (X s a) μ) (hp : ∀ s a j y, μ.real (X s a j ⁻¹' {y}) = M.prob s a y)
    (hγ0 : (0 : ℝ) ≤ 1 / 2) (hγ1 : (1 / 2 : ℝ) < 1)
    (hV : ∀ s, softValue M (1 / 2) 1 hM hγ0 hγ1 one_pos s ∈ Set.Icc (0 : ℝ) 1)
    {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | ∃ s₀, Real.log (2 * Fintype.card S * Fintype.card A / δ) / (2 * n) <
      softValue M (1 / 2) 1 hM hγ0 hγ1 one_pos s₀ - softPolicyValue M (1 / 2) 1 hM hγ0 hγ1
        (softmaxPolicy (softQ (empiricalMDP M fun s a j => X s a j ω) (1 / 2) 1
          (empiricalMDP_stochastic M _ hn) hγ0 hγ1 one_pos) 1) s₀} ≤ δ := by
  have h := soft_planning_generative hM hγ0 hγ1 one_pos hn X hX hI hp hV hδ
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : ∀ L : ℝ, (1 / 2 : ℝ) ^ 2 * (1 - 0) ^ 2 * L / (4 * 1 * (1 - 1 / 2) ^ 3 * n) =
      L / (2 * n) := fun L => by
    field_simp
    ring
  simpa only [e] using h

/-- **The range of the optimal value.** If the rewards lie in `[r₁, r₂]`, the entropy-regularized
optimal value lies in `[r₁ / (1 - γ), (r₂ + λ log |A|) / (1 - γ)]`. -/
theorem softValue_mem_Icc {S : Type*} [Fintype S] (M : MDP S A ℝ) {γ τ r₁ r₂ : ℝ}
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hτ : 0 < τ)
    (hr : ∀ s a, M.reward s a ∈ Set.Icc r₁ r₂) (s : S) :
    softValue M γ τ hM hγ0 hγ1 hτ s ∈
      Set.Icc (r₁ / (1 - γ)) ((r₂ + τ * Real.log (Fintype.card A)) / (1 - γ)) := by
  have : Nonempty S := ⟨s⟩
  set V := softValue M γ τ hM hγ0 hγ1 hτ with hV
  have hfix : ∀ s, V s = τ * Real.logSumExp (fun a => qValue M γ V s a / τ) := fun s =>
    (congrFun (ContractingWith.fixedPoint_isFixedPt
      (softBellman_contracting hM hγ0 hγ1 hτ)) s).symm
  have hc : 0 < 1 - γ := by linarith
  -- `q a ≤ τ logSumExp (q / τ) ≤ max q + τ log |A|`.
  have hlow : ∀ s a, qValue M γ V s a ≤ V s := fun s a => by
    rw [hfix s, Real.logSumExp]
    have h1 : Real.exp (qValue M γ V s a / τ) ≤ ∑ b, Real.exp (qValue M γ V s b / τ) :=
      single_le_sum (f := fun b => Real.exp (qValue M γ V s b / τ))
        (fun b _ => (Real.exp_pos _).le) (mem_univ a)
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    have := mul_le_mul_of_nonneg_left h2 hτ.le
    rwa [mul_div_cancel₀ _ hτ.ne'] at this
  have hup : ∀ s, ∃ a, V s ≤ qValue M γ V s a + τ * Real.log (Fintype.card A) := fun s => by
    obtain ⟨a, ha⟩ := Finite.exists_max (fun b => qValue M γ V s b)
    refine ⟨a, ?_⟩
    rw [hfix s, Real.logSumExp]
    have hA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
    have h1 : ∑ b, Real.exp (qValue M γ V s b / τ) ≤
        Fintype.card A * Real.exp (qValue M γ V s a / τ) := by
      calc ∑ b, Real.exp (qValue M γ V s b / τ) ≤ ∑ _b : A, Real.exp (qValue M γ V s a / τ) :=
            sum_le_sum fun b _ => Real.exp_le_exp.2 (div_le_div_of_nonneg_right (ha b) hτ.le)
        _ = Fintype.card A * Real.exp (qValue M γ V s a / τ) := by
            rw [sum_const, card_univ, nsmul_eq_mul]
    have h2 := Real.log_le_log (Real.sum_exp_pos _) h1
    rw [Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
    have := mul_le_mul_of_nonneg_left h2 hτ.le
    rw [mul_add, mul_div_cancel₀ _ hτ.ne'] at this
    linarith
  -- `∑ P V` lies between the minimum and the maximum of `V`.
  obtain ⟨sm, hsm⟩ := Finite.exists_min V
  obtain ⟨sM, hsM⟩ := Finite.exists_max V
  have hPV : ∀ s a, V sm ≤ ∑ y, M.prob s a y * V y ∧ ∑ y, M.prob s a y * V y ≤ V sM :=
    fun s a => by
      have h1 : ∑ y, M.prob s a y * V sm ≤ ∑ y, M.prob s a y * V y :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hsm y) (hM.1 s a y)
      have h2 : ∑ y, M.prob s a y * V y ≤ ∑ y, M.prob s a y * V sM :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hsM y) (hM.1 s a y)
      rw [← sum_mul, hM.2 s a, one_mul] at h1 h2
      exact ⟨h1, h2⟩
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  have hm : r₁ / (1 - γ) ≤ V sm := by
    have h1 := hlow sm a₀
    have h2 : r₁ + γ * V sm ≤ qValue M γ V sm a₀ := by
      rw [qValue]
      linarith [(hr sm a₀).1, mul_le_mul_of_nonneg_left (hPV sm a₀).1 hγ0]
    rw [div_le_iff₀ hc]
    linarith
  have hMx : V sM ≤ (r₂ + τ * Real.log (Fintype.card A)) / (1 - γ) := by
    obtain ⟨a, ha⟩ := hup sM
    have h2 : qValue M γ V sM a ≤ r₂ + γ * V sM := by
      rw [qValue]
      linarith [(hr sM a).2, mul_le_mul_of_nonneg_left (hPV sM a).2 hγ0]
    rw [le_div_iff₀ hc]
    linarith
  exact ⟨hm.trans (hsm s), (hsM s).trans hMx⟩

/-- **Two states and two actions.** With rewards in `[0, 1]`, `γ = 1/2` and `λ = 1`, the optimal
value lies in `[0, 2 (1 + log 2)]`, and the soft-max policy of the empirical process loses more
than `2 (1 + log 2)² log (8 / δ) / n` at some state with outer probability at most `δ`. -/
theorem two_state_rate (M : MDP (Fin 2) (Fin 2) ℝ) (hM : M.Stochastic)
    (hr : ∀ s a, M.reward s a ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : 0 < n) {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} (X : Fin 2 → Fin 2 → Fin n → Ω → Fin 2)
    (hX : ∀ s a j, Measurable (X s a j)) (hI : ∀ s a, iIndepFun (X s a) μ)
    (hp : ∀ s a j y, μ.real (X s a j ⁻¹' {y}) = M.prob s a y)
    (hγ0 : (0 : ℝ) ≤ 1 / 2) (hγ1 : (1 / 2 : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | ∃ s₀, 2 * (1 + Real.log 2) ^ 2 * Real.log (8 / δ) / n <
      softValue M (1 / 2) 1 hM hγ0 hγ1 one_pos s₀ - softPolicyValue M (1 / 2) 1 hM hγ0 hγ1
        (softmaxPolicy (softQ (empiricalMDP M fun s a j => X s a j ω) (1 / 2) 1
          (empiricalMDP_stochastic M _ hn) hγ0 hγ1 one_pos) 1) s₀} ≤ δ := by
  have hV : ∀ s, softValue M (1 / 2) 1 hM hγ0 hγ1 one_pos s ∈
      Set.Icc (0 : ℝ) (2 * (1 + Real.log 2)) := fun s => by
    have h := softValue_mem_Icc M hM hγ0 hγ1 one_pos hr s
    simp only [Fintype.card_fin, Nat.cast_ofNat, one_mul] at h
    have e1 : (0 : ℝ) / (1 - 1 / 2) = 0 := by norm_num
    have e2 : (1 + Real.log 2) / (1 - 1 / 2) = 2 * (1 + Real.log 2) := by ring
    rwa [e1, e2] at h
  have h := soft_planning_generative hM hγ0 hγ1 one_pos hn X hX hI hp hV hδ
  have e : ∀ m : ℕ, (1 / 2 : ℝ) ^ 2 * (2 * (1 + Real.log 2) - 0) ^ 2 *
      Real.log (2 * Fintype.card (Fin 2) * Fintype.card (Fin 2) / δ) /
        (4 * 1 * (1 - 1 / 2) ^ 3 * m) = 2 * (1 + Real.log 2) ^ 2 * Real.log (8 / δ) / m :=
    fun m => by
      simp only [Fintype.card_fin, Nat.cast_ofNat]
      have e8 : (2 : ℝ) * 2 * 2 / δ = 8 / δ := by norm_num
      rw [e8]
      ring
  simpa only [e] using h

end CSLibExtTest.Algorithms.Lean.MDP.SoftPlanningFastRate
