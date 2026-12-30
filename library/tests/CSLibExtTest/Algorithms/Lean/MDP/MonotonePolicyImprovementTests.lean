/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.MonotonePolicyImprovement

/-!
# Tests for monotone reweighting of a policy

* Two actions with the uniform policy, values `0` and `1`, and `g = exp`: the reweighted mean
  `e / (1 + e)` is at least the mean `1 / 2`.
* A constant action value gives equality, for every positive nondecreasing `g`.
* With strictly increasing `g = exp`, equality forces `q` to be constant on the support.
* Logits plus the identity transform of the values: the softmax mean does not decrease.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.MonotonePolicyImprovement

open Cslib.Algorithms.Lean.MonotonePolicyImprovement Real

/-- The uniform policy on `Bool`. -/
noncomputable def unif : Bool → ℝ := fun _ => 1 / 2

theorem unif_nonneg (a : Bool) : 0 ≤ unif a := by norm_num [unif]

theorem sum_unif : ∑ a, unif a = 1 := by norm_num [unif, Fintype.sum_bool]

/-- The action values `1` for `true` and `0` for `false`. -/
def val : Bool → ℝ := fun b => if b then 1 else 0

example : (1 : ℝ) / 2 ≤ exp 1 / (1 + exp 1) := by
  have h := (sum_mul_le_sum_reweight_mul unif unif_nonneg sum_unif val (g := exp)
    (fun _ => exp_pos _) exp_monotone).1
  simp only [unif, val, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, exp_zero,
    mul_one, mul_zero, add_zero] at h
  have e : exp 1 / (1 + exp 1) = 1 / 2 * exp 1 / (1 / 2 * exp 1 + 1 / 2) := by
    field_simp
    ring
  rw [e]
  exact h

example (c : ℝ) {g : ℝ → ℝ} (hg0 : ∀ x, 0 < g x) (hg : Monotone g) :
    ∑ a, unif a * g ((fun _ => c) a) / (∑ b, unif b * g ((fun _ => c) b)) * (fun _ => c) a =
      ∑ a, unif a * (fun _ => c) a :=
  (sum_mul_le_sum_reweight_mul unif unif_nonneg sum_unif (fun _ => c) hg0 hg).2.1
    fun _ _ _ _ => rfl

example (q : Bool → ℝ)
    (heq : ∑ a, unif a * exp (q a) / (∑ b, unif b * exp (q b)) * q a = ∑ a, unif a * q a) :
    q true = q false :=
  (sum_mul_le_sum_reweight_mul unif unif_nonneg sum_unif q (fun _ => exp_pos _)
    exp_monotone).2.2 exp_strictMono heq true false (by norm_num [unif]) (by norm_num [unif])

example (z q : Bool → ℝ) :
    ∑ a, softmax z a * q a ≤ ∑ a, softmax (fun a => z a + q a) a * q a :=
  sum_softmax_mul_le_sum_softmax_add_mul z q monotone_id

end CSLibExtTest.Algorithms.Lean.MDP.MonotonePolicyImprovement
