/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.VTraceOperator
public import CSLibExtTest.Algorithms.Lean.MDP.VTraceTests
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# V-trace operator tests

One state, two actions, and the policies of `VTraceTests`: the uniform policy `μ₀` and the policy
`π₀` that always takes the first action.

* With `γ = 0` the operator is `V(x) + 𝔼_μ[ρ_0 (r_0 - V(x_0))]`: for the target `π₀`, the
  behaviour `μ₀`, rewards `1, 0` and `ρ̄ = 3/2`, the weight of the first action is truncated to
  `3/2` and `𝓡0 = (1/2)(3/2) = 3/4`.
* A zero-probability action: for the behaviour `π₀`, which never takes the second action, and the
  target `μ₀`, with `ρ̄ = c̄ = 1` and `γ = 0`, the second action's weight is `min(1, (1/2)/0) = 0`
  by the convention `x / 0 = 0`, it has mass `0`, and `𝓡0 = 1/2`.
* Consistency with the n-step target: on-policy, with `π = μ = μ₀`, rewards `1`, `ρ̄ = c̄ = 1`,
  `γ = 1/2` and `V = 0`, every expectation of the series is `1`; the first two terms sum to
  `3/2`, the two-step V-trace target `nStepTarget` of a segment with rewards `1`, and the operator
  is `𝓡0 = ∑_t (1/2)^t = 2`.
* Off-policy with traces: for the target `π₀`, the behaviour `μ₀`, rewards `1, 0`, `γ = 1/2`,
  `ρ̄ = 3/2` and `c̄ = 1/2`, the trace kernel is `K = (1/2) min(1/2, 2) = 1/4`, the one-step
  correction `g = (1/2) min(3/2, 2) = 3/4`, and `𝓡0 = (3/4) ∑_t (1/8)^t = 6/7`. Truncating the
  traces at `ρ̄` would give `6/5`, and a trace product that included `c_t` would give `3/7`.
* Negative controls for the series `∑_t γ^t K^t g`, outside the parameters of the operator:
  - with `c̄ = -2 < 0` and `γ = 3/4`, the terms are `(-3/2)^t` and the series diverges;
  - with `γ = 1`, on-policy and rewards `1`, the terms are `1` and the series diverges.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.VTraceOperatorTests

open Convexity Finset Matrix
open Cslib.Algorithms.Lean.MarkovDecision.Simplex (StochasticPolicy)
open Cslib.Algorithms.Lean.MarkovDecision.VTrace
open Cslib.Algorithms.Lean.MarkovDecision.VTraceTests

/-- One state and two actions; the first action earns `1`. -/
def mdp₁ : MDP Unit (Fin 2) ℝ where
  reward _ a := if a = 0 then 1 else 0
  prob _ _ _ := 1

theorem mdp₁_stochastic : mdp₁.Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [mdp₁]⟩

/-- One state and two actions, both earning `1`. -/
def mdpOne : MDP Unit (Fin 2) ℝ where
  reward _ _ := 1
  prob _ _ _ := 1

theorem mdpOne_stochastic : mdpOne.Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [mdpOne]⟩

/-- `γ = 0`, `ρ̄ = 3/2`, `c̄ = 1`. -/
noncomputable def Pz : Parameters where
  discount := 0
  rhoBar := 3 / 2
  cBar := 1
  discount_nonneg := le_rfl
  discount_lt_one := zero_lt_one
  cBar_nonneg := zero_le_one
  cBar_le_rhoBar := by norm_num

/-- `γ = 0`, `ρ̄ = c̄ = 1`. -/
noncomputable def Pz₁ : Parameters where
  discount := 0
  rhoBar := 1
  cBar := 1
  discount_nonneg := le_rfl
  discount_lt_one := zero_lt_one
  cBar_nonneg := zero_le_one
  cBar_le_rhoBar := le_rfl

-- With `γ = 0` only the term `t = 0` remains: `𝓡V(x) = V(x) + g(x)`.
theorem operator_discount_zero (P : Parameters) (hP : P.discount = 0) {M : MDP Unit (Fin 2) ℝ}
    (hM : M.Stochastic) (π μ : StochasticPolicy Unit (Fin 2)) (V : Unit → ℝ) :
    operator P M hM π μ V () = V () + oneStep P.rhoBar P.discount M π μ V () := by
  rw [operator_eq_tsum_mulVec, tsum_eq_single 0 fun t ht => by rw [hP, zero_pow ht, zero_mul]]
  simp

/-- `γ = 0`: the weight of the first action is truncated to `3/2`, and `𝓡0 = 3/4`. -/
theorem operator_zero_discount :
    operator Pz mdp₁ mdp₁_stochastic π₀ μ₀ (fun _ => 0) () = 3 / 4 := by
  rw [operator_discount_zero Pz rfl]
  simp only [oneStep, truncatedRatio, Fin.sum_univ_two, μ₀_prob, π₀_prob, mdp₁, Pz]
  norm_num

/-- A zero-probability action: the behaviour `π₀` never takes the second action, and
`𝓡0 = 1/2`. -/
theorem operator_zero_probability_action :
    operator Pz₁ mdp₁ mdp₁_stochastic μ₀ π₀ (fun _ => 0) () = 1 / 2 := by
  rw [operator_discount_zero Pz₁ rfl]
  simp only [oneStep, truncatedRatio, Fin.sum_univ_two, μ₀_prob, π₀_prob, mdp₁, Pz₁]
  norm_num

/-- The weight of the zero-probability action is `min(1, (1/2)/0) = 0`. -/
theorem truncatedRatio_zero_probability : truncatedRatio 1 μ₀ π₀ () 1 = 0 := by
  simp [truncatedRatio, μ₀_prob, π₀_prob]

/-! ### Consistency with the n-step target -/

lemma traceKernel_mdpOne : traceKernel 1 mdpOne μ₀ μ₀ = 1 := by
  ext i j
  simp [traceKernel, truncatedRatio, μ₀_prob, mdpOne]

lemma oneStep_mdpOne : oneStep 1 (1 / 2) mdpOne μ₀ μ₀ (fun _ => 0) = fun _ => 1 := by
  funext x
  simp [oneStep, truncatedRatio, μ₀_prob, mdpOne]

/-- On-policy with rewards `1`, every expectation of the series is `1`. -/
theorem expectedTerm_mdpOne (t : ℕ) :
    expectedTerm P₁ mdpOne mdpOne_stochastic μ₀ μ₀ (fun _ => 0) () t = 1 := by
  rw [expectedTerm_eq_mulVec]
  change (traceKernel 1 mdpOne μ₀ μ₀ ^ t *ᵥ oneStep 1 (1 / 2) mdpOne μ₀ μ₀ (fun _ => 0)) () = 1
  rw [traceKernel_mdpOne, one_pow, Matrix.one_mulVec, oneStep_mdpOne]

/-- The first two terms of the series sum to the two-step V-trace target of a segment with
rewards `1`. -/
theorem partialSum_eq_nStepTarget :
    ∑ t ∈ range 2, P₁.discount ^ t *
        expectedTerm P₁ mdpOne mdpOne_stochastic μ₀ μ₀ (fun _ => 0) () t =
      nStepTarget P₁ μ₀ μ₀ (fun _ => 0) seg₂ := by
  obtain ⟨-, h₁, h₂⟩ := nStepTarget_self P₁ le_rfl μ₀ (fun _ => 0) seg₂
  rw [h₁, h₂]
  simp only [expectedTerm_mdpOne, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [seg₂, P₁, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]

/-- On-policy with rewards `1`, `𝓡0 = ∑_t (1/2)^t = 2`. -/
theorem operator_mdpOne : operator P₁ mdpOne mdpOne_stochastic μ₀ μ₀ (fun _ => 0) () = 2 := by
  simp only [operator, expectedTerm_mdpOne, mul_one, zero_add]
  change ∑' t : ℕ, (1 / 2 : ℝ) ^ t = 2
  exact tsum_geometric_two

/-! ### Off-policy with traces -/

lemma traceKernel_P₃ : traceKernel P₃.cBar mdp₁ π₀ μ₀ = (1 / 4 : ℝ) • 1 := by
  ext i j
  simp [traceKernel, truncatedRatio, μ₀_prob, π₀_prob, mdp₁, P₃]
  norm_num

lemma oneStep_P₃ : oneStep P₃.rhoBar P₃.discount mdp₁ π₀ μ₀ (fun _ => 0) = fun _ => 3 / 4 := by
  funext x
  simp [oneStep, truncatedRatio, μ₀_prob, π₀_prob, mdp₁, P₃]
  norm_num

/-- Off-policy with traces truncated at `c̄ = 1/2 < ρ̄ = 3/2`: `𝓡0 = 6/7`. -/
theorem operator_off_policy :
    operator P₃ mdp₁ mdp₁_stochastic π₀ μ₀ (fun _ => 0) () = 6 / 7 := by
  rw [operator_eq_tsum_mulVec, traceKernel_P₃, oneStep_P₃]
  have hterm : ∀ t : ℕ, P₃.discount ^ t * (((1 / 4 : ℝ) • (1 : Matrix Unit Unit ℝ)) ^ t *ᵥ
      fun _ => (3 / 4 : ℝ)) () = 3 / 4 * (1 / 8 : ℝ) ^ t := by
    intro t
    rw [smul_pow, one_pow, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
    change (1 / 2 : ℝ) ^ t * ((1 / 4) ^ t * (3 / 4)) = _
    rw [show (1 / 8 : ℝ) = 1 / 2 * (1 / 4) by norm_num, mul_pow]
    ring
  simp only [hterm, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8)
    (by norm_num : (1 / 8 : ℝ) < 1)]
  norm_num

/-! ### Negative controls -/

lemma traceKernel_neg_two : traceKernel (-2) mdpOne μ₀ μ₀ = (-2 : ℝ) • 1 := by
  ext i j
  simp [traceKernel, truncatedRatio, μ₀_prob, mdpOne]
  norm_num

/-- A negative control for `c̄ ≥ 0`: with `c̄ = -2` and `γ = 3/4`, the series diverges. -/
theorem not_summable_negative_level :
    ¬ Summable fun t : ℕ => (3 / 4 : ℝ) ^ t *
      (traceKernel (-2) mdpOne μ₀ μ₀ ^ t *ᵥ oneStep 1 (3 / 4) mdpOne μ₀ μ₀ (fun _ => 0)) () := by
  have hg : oneStep 1 (3 / 4) mdpOne μ₀ μ₀ (fun _ => 0) = fun _ => 1 := by
    funext x
    simp [oneStep, truncatedRatio, μ₀_prob, mdpOne]
  have hterm : ∀ t : ℕ, (3 / 4 : ℝ) ^ t *
      (traceKernel (-2) mdpOne μ₀ μ₀ ^ t *ᵥ oneStep 1 (3 / 4) mdpOne μ₀ μ₀ (fun _ => 0)) () =
        (-3 / 2 : ℝ) ^ t := by
    intro t
    rw [traceKernel_neg_two, smul_pow, one_pow, Matrix.smul_mulVec, Matrix.one_mulVec, hg,
      Pi.smul_apply, smul_eq_mul, mul_one, ← mul_pow]
    norm_num
  simp only [hterm, summable_geometric_iff_norm_lt_one]
  norm_num

/-- A negative control for `γ < 1`: with `γ = 1`, on-policy and rewards `1`, the series
diverges. -/
theorem not_summable_discount_one :
    ¬ Summable fun t : ℕ => (1 : ℝ) ^ t *
      (traceKernel 1 mdpOne μ₀ μ₀ ^ t *ᵥ oneStep 1 1 mdpOne μ₀ μ₀ (fun _ => 0)) () := by
  have hg : oneStep 1 1 mdpOne μ₀ μ₀ (fun _ => 0) = fun _ => 1 := by
    funext x
    simp [oneStep, truncatedRatio, μ₀_prob, mdpOne]
  simp only [traceKernel_mdpOne, one_pow, Matrix.one_mulVec, hg, mul_one]
  rw [show (fun _ : ℕ => (1 : ℝ)) = fun t : ℕ => (1 : ℝ) ^ t from funext fun t => (one_pow t).symm,
    summable_geometric_iff_norm_lt_one]
  norm_num

end Cslib.Algorithms.Lean.MarkovDecision.VTraceOperatorTests
