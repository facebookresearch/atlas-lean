/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.OptimisticPolicyIteration
import Mathlib.Analysis.PSeries

/-!
# Tests for the convergence of optimistic policy iteration

* Without noise, the averages can be taken `0`: the estimates converge to the optimal value and
  the greedy rules are eventually optimal.
* With all step sizes equal to `1`, the recursion is policy iteration.
* Square-integrable noise with conditional mean `0` and conditional second moment at most `K`
  satisfies the noise hypothesis of the almost-sure statement.
* Deterministic nonnegative step sizes with a divergent sum and a summable sequence of squares,
  the conditions of the source, are at most `1` from some time on, and the almost-sure statement
  applies to the process started at that time.
* The harmonic step sizes `1 / (t + 1)` have a divergent sum, and their squares sum to at most
  `2`.
* One state, one action with reward `1` and `γ = 1/2`, harmonic step sizes and `V₀ = 0`: the
  estimates are `0, 2, 2, …`, and the theorem gives their limit `2`, the optimal value.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.OptimisticPolicyIteration

open Cslib.Algorithms.Lean.MarkovDecision Filter Topology MeasureTheory
open Cslib.MachineLearning.StochasticApproximation.NoiseAveraging

section General

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}
  (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

-- Without noise.
example {V : ℕ → S → ℝ} {μ : ℕ → S → A} {α : ℕ → ℝ} (hα : ∀ t, α t ∈ Set.Icc (0 : ℝ) 1)
    (hdiv : Tendsto (fun n => ∑ t ∈ Finset.range n, α t) atTop atTop)
    (hgreedy : ∀ t, policyBellman M γ (μ t) (V t) = bellman M γ (V t))
    (hV : ∀ t s, V (t + 1) s = (1 - α t) * V t s + α t * policyValue M γ hM hγ0 hγ1 (μ t) s) :
    Tendsto V atTop (𝓝 (optimalValue M γ hM hγ0 hγ1)) ∧
      ∀ᶠ t in atTop, policyValue M γ hM hγ0 hγ1 (μ t) = optimalValue M γ hM hγ0 hγ1 :=
  tendsto_optimisticPolicyIteration hM hγ0 hγ1 (w := 0) (z := 0) (z' := 0) hα hdiv hgreedy
    (fun t s => by simp [hV]) (fun _ _ => by simp) (fun _ _ => by simp) tendsto_const_nhds
    tendsto_const_nhds

-- Policy iteration: every step size is `1`.
example {V : ℕ → S → ℝ} {μ : ℕ → S → A}
    (hgreedy : ∀ t, policyBellman M γ (μ t) (V t) = bellman M γ (V t))
    (hV : ∀ t, V (t + 1) = policyValue M γ hM hγ0 hγ1 (μ t)) :
    ∀ᶠ t in atTop, policyValue M γ hM hγ0 hγ1 (μ t) = optimalValue M γ hM hγ0 hγ1 := by
  refine (tendsto_optimisticPolicyIteration hM hγ0 hγ1 (α := fun _ => 1) (w := 0) (z := 0)
    (z' := 0) (fun _ => ⟨zero_le_one, le_rfl⟩) ?_ hgreedy (fun t s => by simp [hV])
    (fun _ _ => by simp) (fun _ _ => by simp) tendsto_const_nhds tendsto_const_nhds).2
  simpa using tendsto_natCast_atTop_atTop

-- Square-integrable noise with the usual conditional moments.
example {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {V : ℕ → Ω → S → ℝ} {μ : ℕ → Ω → S → A} {α : ℕ → Ω → ℝ}
    {w : ℕ → Ω → S → ℝ} {C K : ℝ} (hα_adapted : StronglyAdapted ℱ α)
    (hμ_meas : ∀ t s a, MeasurableSet[ℱ t] {ω | μ t ω s = a})
    (hw_meas : ∀ t s, StronglyMeasurable[ℱ (t + 1)] fun ω => w t ω s)
    (hw2 : ∀ t s, MemLp (fun ω => w t ω s) 2 P)
    (hmean : ∀ t s, P[fun ω => w t ω s | ℱ t] =ᵐ[P] 0)
    (hsq : ∀ t s, P[fun ω => w t ω s ^ 2 | ℱ t] ≤ᵐ[P] fun _ => K)
    (hα01 : ∀ᵐ ω ∂P, ∀ t, α t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂P, Tendsto (fun n => ∑ t ∈ Finset.range n, α t ω) atTop atTop)
    (hα_sq : ∀ᵐ ω ∂P, ∀ n, ∑ t ∈ Finset.range n, α t ω ^ 2 ≤ C)
    (hgreedy : ∀ᵐ ω ∂P, ∀ t, policyBellman M γ (μ t ω) (V t ω) = bellman M γ (V t ω))
    (hV : ∀ᵐ ω ∂P, ∀ t s, V (t + 1) ω s =
      (1 - α t ω) * V t ω s + α t ω * (policyValue M γ hM hγ0 hγ1 (μ t ω) s + w t ω s)) :
    ∀ᵐ ω ∂P, Tendsto (fun t => V t ω) atTop (𝓝 (optimalValue M γ hM hγ0 hγ1)) :=
  (ae_tendsto_optimisticPolicyIteration hM hγ0 hγ1 hα_adapted hμ_meas hw_meas
    (fun t s => IsCenteredNoise.of_memLp (hw2 t s) (hmean t s) (hsq t s)) hα01 hα_div hα_sq
    hgreedy hV).mono fun _ h => h.1

-- Deterministic step sizes as in the source: from a time on they are at most `1`.
example {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {V : ℕ → Ω → S → ℝ} {μ : ℕ → Ω → S → A} {a : ℕ → ℝ}
    {w : ℕ → Ω → S → ℝ} {K : ℝ}
    (hμ_meas : ∀ t s b, MeasurableSet[ℱ t] {ω | μ t ω s = b})
    (hw_meas : ∀ t s, StronglyMeasurable[ℱ (t + 1)] fun ω => w t ω s)
    (hw : ∀ t s, IsCenteredNoise (ℱ t) P (fun ω => w t ω s) fun _ => K)
    (ha0 : ∀ t, 0 ≤ a t) (ha_div : Tendsto (fun n => ∑ t ∈ Finset.range n, a t) atTop atTop)
    (ha_sq : Summable fun t => a t ^ 2)
    (hgreedy : ∀ᵐ ω ∂P, ∀ t, policyBellman M γ (μ t ω) (V t ω) = bellman M γ (V t ω))
    (hV : ∀ᵐ ω ∂P, ∀ t s, V (t + 1) ω s =
      (1 - a t) * V t ω s + a t * (policyValue M γ hM hγ0 hγ1 (μ t ω) s + w t ω s)) :
    ∀ᵐ ω ∂P, Tendsto (fun t => V t ω) atTop (𝓝 (optimalValue M γ hM hγ0 hγ1)) := by
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, ∀ t ≥ t₀, a t ≤ 1 := by
    have h := ha_sq.tendsto_atTop_zero.eventually (ge_mem_nhds zero_lt_one)
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 h
    exact ⟨t₀, fun t ht => by nlinarith [ht₀ t ht, ha0 t]⟩
  let ℱ' : Filtration ℕ m0 :=
    ⟨fun t => ℱ (t₀ + t), fun i j hij => ℱ.mono (by omega), fun t => ℱ.le _⟩
  have hsplit : ∀ (f : ℕ → ℝ) n, ∑ t ∈ Finset.range n, f (t₀ + t) =
      ∑ t ∈ Finset.range (t₀ + n), f t - ∑ t ∈ Finset.range t₀, f t := fun f n => by
    rw [Finset.sum_range_add]
    ring
  have hdiv : Tendsto (fun n => ∑ t ∈ Finset.range n, a (t₀ + t)) atTop atTop := by
    simp only [hsplit]
    exact tendsto_atTop_add_const_right _ _
      (ha_div.comp (tendsto_atTop_mono (fun n => Nat.le_add_left n t₀) tendsto_id))
  have hsq : ∀ n, ∑ t ∈ Finset.range n, a (t₀ + t) ^ 2 ≤ ∑' t, a t ^ 2 := fun n => by
    rw [hsplit (fun t => a t ^ 2)]
    have h1 := ha_sq.sum_le_tsum (Finset.range (t₀ + n)) fun t _ => sq_nonneg (a t)
    have h2 : 0 ≤ ∑ t ∈ Finset.range t₀, a t ^ 2 := Finset.sum_nonneg fun t _ => sq_nonneg _
    linarith
  have h := ae_tendsto_optimisticPolicyIteration hM hγ0 hγ1 (ℱ := ℱ')
    (V := fun t => V (t₀ + t)) (μ := fun t => μ (t₀ + t)) (α := fun t _ => a (t₀ + t))
    (w := fun t => w (t₀ + t)) (C := ∑' t, a t ^ 2) (K := K)
    (fun _ => stronglyMeasurable_const) (fun t s b => hμ_meas (t₀ + t) s b)
    (fun t s => hw_meas (t₀ + t) s) (fun t s => hw (t₀ + t) s)
    (ae_of_all _ fun _ t => ⟨ha0 _, ht₀ _ (by omega)⟩) (ae_of_all _ fun _ => hdiv)
    (ae_of_all _ fun _ => hsq) (hgreedy.mono fun _ h t => h _)
    (hV.mono fun _ h t s => h (t₀ + t) s)
  filter_upwards [h] with ω hω
  exact (tendsto_add_atTop_iff_nat t₀).1 (by simpa only [add_comm] using hω.1)

end General

section Harmonic

-- The harmonic step sizes have a divergent sum.
example : Tendsto (fun n => ∑ t ∈ Finset.range n, (1 / ((t : ℝ) + 1))) atTop atTop :=
  Real.tendsto_sum_range_one_div_nat_succ_atTop

/-- The squares of the harmonic step sizes sum to at most `2 - 1 / (n + 1)` over `n + 1` terms. -/
theorem sum_range_succ_sq_harmonic_le (n : ℕ) :
    ∑ t ∈ Finset.range (n + 1), (1 / ((t : ℝ) + 1)) ^ 2 ≤ 2 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have key : (1 / (((n + 1 : ℕ) : ℝ) + 1)) ^ 2 ≤
        1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      rw [div_sub_div _ _ h1.ne' (by positivity), div_pow, one_pow, div_le_div_iff₀
        (by positivity) (by positivity)]
      nlinarith
    linarith

theorem sum_range_sq_harmonic_le (n : ℕ) : ∑ t ∈ Finset.range n, (1 / ((t : ℝ) + 1)) ^ 2 ≤ 2 := by
  cases n with
  | zero => norm_num
  | succ n =>
    refine (sum_range_succ_sq_harmonic_le n).trans ?_
    have : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith

end Harmonic

section OneState

/-- One state and one action, with reward `1`. -/
def unitMDP : MDP Unit Unit ℝ := ⟨fun _ _ => 1, fun _ _ _ => 1⟩

theorem unitMDP_stochastic : unitMDP.Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [unitMDP]⟩

theorem policyBellman_unitMDP (μ : Unit → Unit) (V : Unit → ℝ) :
    policyBellman unitMDP (1 / 2) μ V = fun _ => 1 + 1 / 2 * V () := by
  funext s
  simp [policyBellman, qValue, unitMDP]

theorem bellman_unitMDP (V : Unit → ℝ) :
    bellman unitMDP (1 / 2) V = fun _ => 1 + 1 / 2 * V () := by
  funext s
  simp [bellman, qValue, unitMDP]

theorem policyValue_unitMDP (μ : Unit → Unit) :
    policyValue unitMDP (1 / 2) unitMDP_stochastic (by norm_num) (by norm_num) μ =
      fun _ => 2 :=
  (eq_policyValue_of_policyBellman_eq unitMDP_stochastic (by norm_num) (by norm_num) μ
    (by rw [policyBellman_unitMDP]; norm_num)).symm

theorem optimalValue_unitMDP :
    optimalValue unitMDP (1 / 2) unitMDP_stochastic (by norm_num) (by norm_num) = fun _ => 2 :=
  (eq_optimalValue_of_bellman_eq unitMDP_stochastic (by norm_num) (by norm_num)
    (by rw [bellman_unitMDP]; norm_num)).symm

/-- The estimates `V₀ = 0` and `Vₜ = 2` for `t ≥ 1`. -/
noncomputable def estimates (t : ℕ) (_ : Unit) : ℝ := if t = 0 then 0 else 2

example : Tendsto estimates atTop (𝓝 fun _ => 2) := by
  have h := (tendsto_optimisticPolicyIteration (M := unitMDP) (γ := 1 / 2) unitMDP_stochastic
    (by norm_num) (by norm_num) (V := estimates) (μ := fun _ _ => ())
    (α := fun t => 1 / ((t : ℝ) + 1)) (w := 0) (z := 0) (z' := 0) (fun t => ⟨by positivity, by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]⟩)
    Real.tendsto_sum_range_one_div_nat_succ_atTop
    (fun t => by rw [policyBellman_unitMDP, bellman_unitMDP])
    (fun t s => by
      rw [policyValue_unitMDP]
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp [estimates]
      · have : (t : ℝ) + 1 ≠ 0 := by positivity
        simp [estimates, Nat.pos_iff_ne_zero.1 ht]
        field_simp
        ring)
    (fun _ _ => by simp) (fun _ _ => by simp) tendsto_const_nhds tendsto_const_nhds).1
  rwa [optimalValue_unitMDP] at h

end OneState

end CSLibExtTest.Algorithms.Lean.MDP.OptimisticPolicyIteration
