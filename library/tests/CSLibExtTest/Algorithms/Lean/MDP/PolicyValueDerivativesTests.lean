/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.PolicyGradient
import CSLibExt.Algorithms.Lean.MDP.PolicyValueDerivatives
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
**Tests of the derivatives of the value from the expansion around the behaviour policy.** With
one state, the expansion of the value of any policy around any other policy stops after its first
term, so one term gives the value itself and all its derivatives. On a process with two states and
the actions *stay* and *move*, around the policy that moves with probability $1/2$, the second term
is $-(t - 1/2)^2 / 2$ at the first state for the policy that moves with probability $t$, with
$\gamma = 1/2$. For a family that moves with probability $1/2 + \theta$ near $\theta = 0$, the
second derivative of the value at $0$ therefore differs from that of the expansion with one term.
For every process and every family of class $C^1$, the derivative of the expansion with one term,
averaged over initial weights, is the derivative given by the policy gradient theorem. The terms
are built here as a sequence that satisfies the two equations of the theorem.

Source: derived here.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.PolicyValueDerivatives

open Cslib.Algorithms.Lean.MarkovDecision
open Cslib.Algorithms.Lean.MarkovDecision.Simplex
open Cslib.Algorithms.Lean.MarkovDecision.Simplex.StochasticPolicy
open Finset Filter Topology

/-! ### The terms of the expansion -/

section Terms

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] {M : MDP S A ℝ} {γ : ℝ}

-- The terms `h_k`, `k ≥ 1`, of the expansion of the value of `π` around `μ`; the value at `0` is
-- not used.
private noncomputable def valueTerm (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π μ : StochasticPolicy S A) : ℕ → S → ℝ
  | 0 => 0
  | 1 => mrpValue (policyKernel M μ) (policyKernel_mem hM μ) hγ0 hγ1
      fun x => ∑ a, (π.prob x a - μ.prob x a) * stochQValue hM hγ0 hγ1 μ x a
  | k + 2 => mrpValue (policyKernel M μ) (policyKernel_mem hM μ) hγ0 hγ1
      fun x => ∑ a, (π.prob x a - μ.prob x a) *
        (γ * ∑ y, M.prob x a y * valueTerm hM hγ0 hγ1 π μ (k + 1) y)

-- The terms satisfy the second equation of the theorem.
private theorem valueTerm_succ (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π μ : StochasticPolicy S A) : ∀ k ≥ 1, valueTerm hM hγ0 hγ1 π μ (k + 1) =
      mrpValue (policyKernel M μ) (policyKernel_mem hM μ) hγ0 hγ1
        fun x => ∑ a, (π.prob x a - μ.prob x a) *
          (γ * ∑ y, M.prob x a y * valueTerm hM hγ0 hγ1 π μ k y)
  | _ + 1, _ => rfl

end Terms

/-! ### One state -/

section OneState

variable {A : Type*} [Fintype A] {M : MDP Unit A ℝ} {γ : ℝ}

-- With one state, the second term vanishes for every pair of policies.
theorem valueTerm_two_unit (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π μ : StochasticPolicy Unit A) : valueTerm hM hγ0 hγ1 π μ 2 = 0 := by
  have h : ∀ a, ∑ y, M.prob () a y * valueTerm hM hγ0 hγ1 π μ 1 y =
      valueTerm hM hγ0 hγ1 π μ 1 () := fun a => by
    have := hM.2 () a
    simp only [Fintype.univ_unit, sum_singleton] at this ⊢
    rw [this, one_mul]
  have hc : (fun x : Unit => ∑ a, (π.prob x a - μ.prob x a) *
      (γ * ∑ y, M.prob x a y * valueTerm hM hγ0 hγ1 π μ 1 y)) = fun _ => 0 := by
    funext x
    obtain rfl : x = () := rfl
    simp only [h, ← sum_mul, sum_sub_distrib, π.sum_prob, μ.sum_prob, sub_self, zero_mul]
  rw [valueTerm, hc, mrpValue_const, zero_div]
  rfl

-- With one state, the first term gives the value exactly.
theorem stochValue_eq_add_valueTerm_unit (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π μ : StochasticPolicy Unit A) :
    stochValue M γ hM hγ0 hγ1 π = stochValue M γ hM hγ0 hγ1 μ + valueTerm hM hγ0 hγ1 π μ 1 := by
  -- in one state, the next state is the same state
  have hP1 : ∀ a, M.prob () a () = 1 := fun a => by
    simpa using hM.2 () a
  have hP : ∀ a (f : Unit → ℝ), ∑ y, M.prob () a y * f y = f () := fun a f => by
    simp [hP1]
  have hK : ∀ (ν : StochasticPolicy Unit A) (f : Unit → ℝ),
      ∑ y, policyKernel M ν () y * f y = f () := fun ν f => by
    simp [policyKernel, hP1, ν.sum_prob]
  set V := stochValue M γ hM hγ0 hγ1 μ
  set h := valueTerm hM hγ0 hγ1 π μ 1
  set rπ := ∑ a, π.prob () a * M.reward () a
  set rμ := ∑ a, μ.prob () a * M.reward () a
  have hV : V () = rμ + γ * V () := by
    have := stochValue_eq hM hγ0 hγ1 μ ()
    simp only [qValue, hP, mul_add, sum_add_distrib, ← sum_mul, μ.sum_prob] at this
    linarith
  have hc : (fun x : Unit => ∑ a, (π.prob x a - μ.prob x a) * stochQValue hM hγ0 hγ1 μ x a) =
      fun _ => rπ - rμ := by
    funext x
    obtain rfl : x = () := rfl
    simp only [stochQValue, qValue, hP, sub_mul, sum_sub_distrib, mul_add, sum_add_distrib,
      ← sum_mul, π.sum_prob, μ.sum_prob]
    ring
  have hh : h () = rπ - rμ + γ * h () := by
    have := mrpValue_eq (policyKernel_mem hM μ) hγ0 hγ1 (fun _ => rπ - rμ) ()
    rw [hK] at this
    have e : h = mrpValue (policyKernel M μ) (policyKernel_mem hM μ) hγ0 hγ1
        (fun _ => rπ - rμ) := by
      simp only [h, valueTerm, hc]
    rw [e]
    exact this
  symm
  refine eq_stochValue hM hγ0 hγ1 π fun x => ?_
  obtain rfl : x = () := rfl
  simp only [qValue, hP, Pi.add_apply, mul_add, sum_add_distrib, ← sum_mul, π.sum_prob]
  linarith

end OneState

/-! ### Two states -/

section TwoStates

-- The action `false` stays and the action `true` moves to the other state; moving from `false`
-- earns `1`, moving from `true` earns `-1`, and staying earns `0`.
private def twoStates : MDP Bool Bool ℝ where
  reward x a := if a then (if x then -1 else 1) else 0
  prob x a y := if a then (if y = x then 0 else 1) else (if y = x then 1 else 0)

private theorem twoStates_stochastic : twoStates.Stochastic := by
  refine ⟨fun x a y => ?_, fun x a => ?_⟩ <;> cases x <;> cases a <;> try cases y
  all_goals simp [twoStates]

private theorem h₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
private theorem h₁ : (1 / 2 : ℝ) < 1 := by norm_num

-- The policy that moves with probability `t` in both states.
private noncomputable def moveWith (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    StochasticPolicy Bool Bool :=
  mix t h0 h1 (ofDet fun _ => false) (ofDet fun _ => true)

private theorem moveWith_prob {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (x a : Bool) :
    (moveWith t h0 h1).prob x a = if a then t else 1 - t := by
  cases a <;> simp [moveWith, mix_prob, ofDet_prob]

-- The behaviour policy moves with probability `1 / 2`.
private noncomputable def half : StochasticPolicy Bool Bool := moveWith (1 / 2) h₀ h₁.le

private theorem half_value :
    stochValue twoStates (1 / 2) twoStates_stochastic h₀ h₁ half =
      fun x => if x then -1 / 2 else 1 / 2 := by
  symm
  refine eq_stochValue twoStates_stochastic h₀ h₁ half fun x => ?_
  cases x <;> simp [half, moveWith_prob, qValue, twoStates] <;> norm_num

private theorem half_qValue (x a : Bool) :
    stochQValue twoStates_stochastic h₀ h₁ half x a =
      (if x then -1 else 1) * (if a then 3 / 4 else 1 / 4) := by
  simp only [stochQValue, qValue, half_value]
  cases x <;> cases a <;> simp [twoStates] <;> norm_num

-- The value under `half` of a reward that changes sign between the states is the reward.
private theorem half_mrpValue {c : Bool → ℝ} (hc : c true = -c false) :
    mrpValue (policyKernel twoStates half) (policyKernel_mem twoStates_stochastic half) h₀ h₁ c =
      c := by
  symm
  refine eq_mrpValue _ h₀ h₁ fun x => ?_
  cases x <;> simp [policyKernel, half, moveWith_prob, twoStates, hc] <;> ring

-- The first term for the policy that moves with probability `t`.
private theorem term_one {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    valueTerm twoStates_stochastic h₀ h₁ (moveWith t h0 h1) half 1 =
      fun x => (if x then -1 else 1) * ((t - 1 / 2) / 2) := by
  have e : (fun x => ∑ a, ((moveWith t h0 h1).prob x a - half.prob x a) *
      stochQValue twoStates_stochastic h₀ h₁ half x a) =
      fun x => (if x then -1 else 1) * ((t - 1 / 2) / 2) := by
    funext x
    simp only [Fintype.sum_bool, half_qValue]
    simp only [half, moveWith_prob]
    cases x <;> simp <;> ring
  rw [valueTerm, e, half_mrpValue (by simp)]

-- The second term for the policy that moves with probability `t`.
private theorem term_two {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    valueTerm twoStates_stochastic h₀ h₁ (moveWith t h0 h1) half 2 =
      fun x => (if x then -1 else 1) * (-((t - 1 / 2) ^ 2 / 2)) := by
  have e : (fun x => ∑ a, ((moveWith t h0 h1).prob x a - half.prob x a) *
      (1 / 2 * ∑ y, twoStates.prob x a y *
        valueTerm twoStates_stochastic h₀ h₁ (moveWith t h0 h1) half 1 y)) =
      fun x => (if x then -1 else 1) * (-((t - 1 / 2) ^ 2 / 2)) := by
    funext x
    simp only [Fintype.sum_bool, term_one]
    simp only [half, moveWith_prob, twoStates]
    cases x <;> simp <;> ring
  rw [valueTerm, e, half_mrpValue (by simp)]

-- A family of policies that moves with probability `1 / 2 + θ` for `θ` near `0`.
private noncomputable def clampT (θ : ℝ) : ℝ := max 0 (min 1 (1 / 2 + θ))

private theorem clampT_nonneg (θ : ℝ) : 0 ≤ clampT θ := le_max_left _ _

private theorem clampT_le_one (θ : ℝ) : clampT θ ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private noncomputable def family (θ : ℝ) : StochasticPolicy Bool Bool :=
  moveWith (clampT θ) (clampT_nonneg θ) (clampT_le_one θ)

private theorem clampT_eventually : clampT =ᶠ[𝓝 0] fun θ => 1 / 2 + θ := by
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2)]
    with θ hθ
  simp only [clampT]
  rw [min_eq_right (by linarith [hθ.2]), max_eq_right (by linarith [hθ.1])]

private theorem family_zero : family 0 = half := by
  have : clampT 0 = 1 / 2 := by norm_num [clampT]
  simp only [family, half]
  congr 1

private theorem contDiffAt_family (x a : Bool) :
    ContDiffAt ℝ 2 (fun θ => (family θ).prob x a) 0 := by
  cases a
  · have h : (fun θ => (family θ).prob x false) =ᶠ[𝓝 0] fun θ => 1 - (1 / 2 + θ) := by
      filter_upwards [clampT_eventually] with θ hθ
      simp [family, moveWith_prob, hθ]
    exact (contDiffAt_const.sub (contDiffAt_const.add contDiffAt_id)).congr_of_eventuallyEq h
  · have h : (fun θ => (family θ).prob x true) =ᶠ[𝓝 0] fun θ => 1 / 2 + θ := by
      filter_upwards [clampT_eventually] with θ hθ
      simp [family, moveWith_prob, hθ]
    exact (contDiffAt_const.add contDiffAt_id).congr_of_eventuallyEq h

-- The second derivative of `θ ↦ -θ² / 2` at `0`, in the direction `1`.
private theorem iteratedFDeriv_neg_sq_div_two :
    iteratedFDeriv ℝ 2 (fun θ : ℝ => -(θ ^ 2 / 2)) 0 (fun _ => 1) = -1 := by
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
  have hd : deriv (fun θ : ℝ => -(θ ^ 2 / 2)) = fun θ => -θ := by
    funext θ
    have h := ((hasDerivAt_pow 2 θ).div_const 2).neg
    rw [show (fun θ : ℝ => -(θ ^ 2 / 2)) = -fun θ => θ ^ 2 / 2 from rfl, h.deriv]
    ring
  have hdd : deriv (fun θ : ℝ => -θ) 0 = -1 := by
    rw [show (fun θ : ℝ => -θ) = -id from rfl, (hasDerivAt_id (0 : ℝ)).neg.deriv]
  simp only [Finset.prod_const_one, one_smul]
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd, hdd]

-- Around the policy that moves with probability `1 / 2`, the second derivative of the value at
-- the first state is not that of the expansion with one term: it needs the second term.
theorem second_derivative_needs_second_term :
    iteratedFDeriv ℝ 2 (fun θ => stochValue twoStates (1 / 2) twoStates_stochastic h₀ h₁
        (family θ) false -
        (stochValue twoStates (1 / 2) twoStates_stochastic h₀ h₁ (family 0) false +
          ∑ k ∈ range 1, valueTerm twoStates_stochastic h₀ h₁ (family θ) (family 0) (k + 1)
            false)) 0
      ≠ 0 := by
  have h := (iteratedFDeriv_value_expansion twoStates_stochastic h₀ h₁ (n := 2)
    contDiffAt_family (h := fun k θ => valueTerm twoStates_stochastic h₀ h₁ (family θ) (family 0) k)
    (fun θ => rfl) (fun k hk θ => valueTerm_succ _ _ _ _ _ k hk)).2.2 1 false le_rfl
  rw [h]
  have e : (fun θ => valueTerm twoStates_stochastic h₀ h₁ (family θ) (family 0) 2 false) =ᶠ[𝓝 0]
      fun θ : ℝ => -(θ ^ 2 / 2) := by
    filter_upwards [clampT_eventually] with θ hθ
    rw [family_zero]
    simp only [family, term_two, hθ]
    simp
  rw [(e.iteratedFDeriv ℝ 2).eq_of_nhds]
  intro h0
  have := congrArg (fun L => L (fun _ => (1 : ℝ))) h0
  simp only [iteratedFDeriv_neg_sq_div_two] at this
  norm_num at this

end TwoStates

/-! ### The first derivative is the policy gradient -/

section PolicyGradient

variable {S A E : Type*} [Fintype S] [DecidableEq S] [Fintype A] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {M : MDP S A ℝ} {γ : ℝ}

-- The expansion with one term, averaged over initial weights `w`, has at the behaviour policy the
-- derivative given by the policy gradient theorem.
theorem hasFDerivAt_expansion_one (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (w : S → ℝ)
    {π : E → StochasticPolicy S A} {θ₀ : E}
    (hπ : ∀ x a, ContDiffAt ℝ 1 (fun θ => (π θ).prob x a) θ₀) :
    HasFDerivAt (fun θ => ∑ x, w x * (stochValue M γ hM hγ0 hγ1 (π θ₀) x +
        ∑ k ∈ range 1, valueTerm hM hγ0 hγ1 (π θ) (π θ₀) (k + 1) x))
      ((1 - γ)⁻¹ • ∑ s, (∑ s₀, w s₀ * occupancy hM hγ0 hγ1 (π θ₀) s₀ s) •
        ∑ a, stochQValue hM hγ0 hγ1 (π θ₀) s a • fderiv ℝ (fun θ => (π θ).prob s a) θ₀) θ₀ := by
  have hmain := hasFDerivAt_policyObjective hM hγ0 hγ1 w
    (D := fun s a => fderiv ℝ (fun θ => (π θ).prob s a) θ₀)
    fun s a => ((hπ s a).differentiableAt (by norm_num)).hasFDerivAt
  obtain ⟨hC, hD, -⟩ := iteratedFDeriv_value_expansion hM hγ0 hγ1 hπ
    (h := fun k θ => valueTerm hM hγ0 hγ1 (π θ) (π θ₀) k) (fun θ => rfl)
    (fun k hk θ => valueTerm_succ _ _ _ _ _ k hk)
  have hV := (contDiffAt_stochValue hM hγ0 hγ1 hπ).1
  have hfd : ∀ x, fderiv ℝ (fun θ => stochValue M γ hM hγ0 hγ1 (π θ₀) x +
      ∑ k ∈ range 1, valueTerm hM hγ0 hγ1 (π θ) (π θ₀) (k + 1) x) θ₀ =
      fderiv ℝ (fun θ => stochValue M γ hM hγ0 hγ1 (π θ) x) θ₀ := by
    intro x
    ext v
    have := congrArg (fun L => L (fun _ => v)) (hD 1 1 x le_rfl le_rfl)
    simpa [iteratedFDeriv_one_apply] using this
  have h1 : HasFDerivAt (fun θ => ∑ x, w x * (stochValue M γ hM hγ0 hγ1 (π θ₀) x +
      ∑ k ∈ range 1, valueTerm hM hγ0 hγ1 (π θ) (π θ₀) (k + 1) x))
      (∑ x, w x • fderiv ℝ (fun θ => stochValue M γ hM hγ0 hγ1 (π θ) x) θ₀) θ₀ := by
    refine HasFDerivAt.fun_sum fun x _ => ?_
    rw [← hfd x]
    exact ((hC 1 x).differentiableAt (by norm_num)).hasFDerivAt.const_mul (w x)
  have h2 : HasFDerivAt (fun θ => policyObjective hM hγ0 hγ1 w (π θ))
      (∑ x, w x • fderiv ℝ (fun θ => stochValue M γ hM hγ0 hγ1 (π θ) x) θ₀) θ₀ :=
    HasFDerivAt.fun_sum fun x _ =>
      ((hV x).differentiableAt (by norm_num)).hasFDerivAt.const_mul (w x)
  rwa [h2.unique hmain] at h1

end PolicyGradient

end CSLibExtTest.Algorithms.Lean.MDP.PolicyValueDerivatives
