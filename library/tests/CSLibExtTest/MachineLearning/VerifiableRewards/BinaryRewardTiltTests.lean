/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.VerifiableRewards.BinaryRewardTilt

/-!
# The KL-regularized optimum for a binary reward: examples

One prompt, two responses, the reward `1` for `true` and `0` for `false`, and the uniform
reference distribution, so that `p = 1/2`:

* the probability of success of the optimum is `e^{1/β} / (e^{1/β} + 1)`, which is `e / (e + 1)` at
  `β = 1` and the reference's `1/2` at `β = 0`, and its odds are `e^{1/β}`;
* it decreases strictly in `β > 0`, from `1` as `β → 0⁺` to `1/2` as `β → ∞`, and the probability
  of the correct response tends to `1` as `β → 0⁺`;
* conditioned on the incorrect responses, the optimum is the reference conditioned on them;
* at `β = 1` the optimal value is `log ((1 + e) / 2)` and the divergence from the reference is
  `e / (1 + e) - log ((1 + e) / 2)`.

The two degenerate rewards: with no correct response (`p = 0`) the probability of success is `0`
for every `β`, and with only correct responses (`p = 1`) it is `1`.
-/

namespace CSLibExtTest.MachineLearning.VerifiableRewards.BinaryRewardTilt

open Filter Topology MeasureTheory InformationTheory
open Cslib.MachineLearning.KLRegularizedReward Cslib.MachineLearning.VerifiableRewards
open scoped ENNReal

/-- The reward `1` for the response `true` and `0` for `false`, at the only prompt. -/
noncomputable def coin : Unit × Bool → ℝ := fun z => if z.2 then 1 else 0

theorem coin_binary : ∀ z, coin z = 0 ∨ coin z = 1 := fun z => by
  unfold coin
  split_ifs <;> simp

/-- The uniform reference distribution on `Bool`. -/
noncomputable def unif : Unit → PMF Bool :=
  fun _ => PMF.ofFintype (fun _ => 2⁻¹) (by
    rw [Fintype.sum_bool]
    exact ENNReal.inv_two_add_inv_two)

theorem unif_apply (b : Bool) : unif () b = 2⁻¹ := PMF.ofFintype_apply _ _

/-- The reference gives the correct response the probability `1/2`. -/
theorem p_unif : ((unif ()).toOuterMeasure {b | coin ((), b) = 1}).toReal = 1 / 2 := by
  have hs : {b | coin ((), b) = 1} = {true} := by
    ext b
    cases b <;> simp [coin]
  rw [hs, PMF.toOuterMeasure_apply_singleton, unif_apply, ENNReal.toReal_inv]
  norm_num

/-- At `β = 1`, the probability of success is `e / (e + 1)`. -/
example : ((optimalPolicy coin unif 1 ()).toOuterMeasure {b | coin ((), b) = 1}).toReal =
    Real.exp 1 / (Real.exp 1 + 1) := by
  have he := Real.exp_pos 1
  rw [success_optimalPolicy coin_binary, p_unif, div_one,
    div_eq_div_iff (by linarith) (by linarith)]
  ring

/-- The odds of success are `e^{1/β}`, for every `β`. -/
example (β : ℝ) :
    ((optimalPolicy coin unif β ()).toOuterMeasure {b | coin ((), b) = 1}).toReal /
        (1 - ((optimalPolicy coin unif β ()).toOuterMeasure {b | coin ((), b) = 1}).toReal) =
      Real.exp (1 / β) := by
  rw [odds_optimalPolicy coin_binary, p_unif]
  norm_num

/-- At `β = 0`, where `1 / β = 0`, the tilt is trivial and the probability of success is that of
the reference, `1/2`. -/
example :
    ((optimalPolicy coin unif 0 ()).toOuterMeasure {b | coin ((), b) = 1}).toReal = 1 / 2 := by
  rw [success_optimalPolicy coin_binary, p_unif, div_zero, Real.exp_zero]
  norm_num

/-- The probability of success decreases strictly in `β > 0`. -/
example : StrictAntiOn
    (fun β => ((optimalPolicy coin unif β ()).toOuterMeasure {b | coin ((), b) = 1}).toReal)
    (Set.Ioi 0) :=
  strictAntiOn_success_optimalPolicy coin_binary unif () (by rw [p_unif]; norm_num)
    (by rw [p_unif]; norm_num)

/-- The probability of success tends to `1` as `β → 0⁺`. -/
example : Tendsto
    (fun β => ((optimalPolicy coin unif β ()).toOuterMeasure {b | coin ((), b) = 1}).toReal)
    (𝓝[>] 0) (𝓝 1) :=
  tendsto_success_optimalPolicy_nhdsGT_zero coin_binary unif () (by rw [p_unif]; norm_num)

/-- The probability of success tends to `1/2` as `β → ∞`. -/
example : Tendsto
    (fun β => ((optimalPolicy coin unif β ()).toOuterMeasure {b | coin ((), b) = 1}).toReal)
    atTop (𝓝 (1 / 2)) := by
  have h := tendsto_success_optimalPolicy_atTop coin_binary unif ()
  rwa [p_unif] at h

/-- The probability of the correct response tends to `1` as `β → 0⁺`: the reference conditioned
on the correct responses is the point mass at `true`. -/
example : Tendsto (fun β => (optimalPolicy coin unif β () true).toReal) (𝓝[>] 0) (𝓝 1) := by
  have h : ∃ y ∈ {b | coin ((), b) = 1}, y ∈ (unif ()).support :=
    ⟨true, by simp [coin], by simp [PMF.mem_support_iff, unif_apply]⟩
  have hlim := tendsto_optimalPolicy_nhdsGT_zero coin_binary unif () h true
  have hval : ((unif ()).filter {b | coin ((), b) = 1} h true).toReal = 1 := by
    rw [PMF.filter_apply, ← PMF.toOuterMeasure_apply, Set.indicator_of_mem (by simp [coin]),
      ENNReal.toReal_mul, ENNReal.toReal_inv, p_unif, unif_apply, ENNReal.toReal_inv]
    norm_num
  rwa [hval] at hlim

/-- Conditioned on the incorrect responses, the optimum is the reference conditioned on them. -/
example (β : ℝ) (h : ∃ y ∈ ({false} : Set Bool), y ∈ (unif ()).support) :
    (optimalPolicy coin unif β ()).filter {false} (support_optimalPolicy coin unif β () ▸ h) =
      (unif ()).filter {false} h :=
  filter_optimalPolicy coin unif β () (c := 0) (fun y hy => by simp_all [coin]) h

/-- At `β = 1`, the optimal value is `log ((1 + e) / 2)`. -/
example : IsGreatest (Set.range (promptObjective coin unif 1 ()))
    ((Real.log ((1 + Real.exp 1) / 2) : ℝ) : EReal) := by
  have h := isGreatest_promptObjective_of_binary coin_binary unif one_pos ()
  rw [p_unif, one_mul, div_one] at h
  convert h using 4
  ring

/-- At `β = 1`, the divergence from the reference is `e / (1 + e) - log ((1 + e) / 2)`. -/
example : (klDiv (optimalPolicy coin unif 1 ()).toMeasure (unif ()).toMeasure : EReal) =
    ((Real.exp 1 / (1 + Real.exp 1) - Real.log ((1 + Real.exp 1) / 2) : ℝ) : EReal) := by
  rw [klDiv_optimalPolicy_of_binary coin_binary, p_unif, div_one, one_mul, EReal.coe_eq_coe_iff]
  have he := Real.exp_pos 1
  rw [show (1 : ℝ) - 1 / 2 + 1 / 2 * Real.exp 1 = (1 + Real.exp 1) / 2 by ring]
  field_simp

/-- With no correct response, the probability of success is `0` for every `β`. -/
example (β : ℝ) :
    ((optimalPolicy (fun _ => (0 : ℝ)) unif β ()).toOuterMeasure
      {b | (fun _ => (0 : ℝ)) ((), b) = 1}).toReal = 0 := by
  rw [success_optimalPolicy fun _ => Or.inl rfl]
  simp

/-- With only correct responses, the probability of success is `1` for every `β`. -/
example (β : ℝ) :
    ((optimalPolicy (fun _ => (1 : ℝ)) unif β ()).toOuterMeasure
      {b | (fun _ => (1 : ℝ)) ((), b) = 1}).toReal = 1 := by
  rw [success_optimalPolicy fun _ => Or.inr rfl]
  have h1 : ((unif ()).toOuterMeasure {b : Bool | (fun _ => (1 : ℝ)) ((), b) = 1}).toReal = 1 := by
    rw [((unif ()).toOuterMeasure_apply_eq_one_iff _).2 (fun b _ => by simp), ENNReal.toReal_one]
  rw [h1, one_mul, add_sub_cancel_right, div_self (Real.exp_pos _).ne']

end CSLibExtTest.MachineLearning.VerifiableRewards.BinaryRewardTilt
