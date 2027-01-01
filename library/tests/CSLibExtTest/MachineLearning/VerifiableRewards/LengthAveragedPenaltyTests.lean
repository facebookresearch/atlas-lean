/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.LengthAveragedPenalty
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for the KL penalty averaged over the tokens of each answer

* Two answers of $1$ and $2$ tokens with a common reward $\rho$ and the uniform reference: there
  is a $c > 0$ such that, for every $\beta > 0$ and every $\rho$, the tilt of
  $\kappa = \rho - \beta c$ maximizes the objective over the laws on the two answers and gives the
  longer answer $1 - (\sqrt{1 + 8e} - 1)/(4e)$.
* The probability of the longer answer lies between $0.65$ and $0.66$.

Every hypothesis of the examples is proved.
-/

open Real Cslib.MachineLearning.VerifiableRewards

-- Lengths `2` for the answer `true` and `1` for the answer `false`.
private noncomputable def twoLengths : Bool → ℝ := fun a => if a then 2 else 1

-- The uniform reference on the two answers.
private noncomputable def uniformRef : Bool → ℝ := fun _ => 1 / 2

example : ∃ c, 0 < c ∧ ∀ β, 0 < β → ∀ ρ : ℝ,
    lengthTilt β twoLengths (fun _ => ρ) uniformRef (ρ - β * c) true =
      1 - (√(1 + 8 * exp 1) - 1) / (4 * exp 1) ∧
    ∀ π : Bool → ℝ, (∀ y, 0 ≤ π y) → ∑ y, π y = 1 →
      lengthAveragedObjective β twoLengths (fun _ => ρ) uniformRef π ≤
        lengthAveragedObjective β twoLengths (fun _ => ρ) uniformRef
          (lengthTilt β twoLengths (fun _ => ρ) uniformRef (ρ - β * c)) := by
  have hℓ : ∀ y, 0 < twoLengths y := fun y => by cases y <;> norm_num [twoLengths]
  have h0 : ∀ y, 0 ≤ uniformRef y := fun y => by norm_num [uniformRef]
  have h1 : ∑ y, uniformRef y = 1 := by norm_num [uniformRef]
  obtain ⟨c, hc, -⟩ := (lengthAveraged_equalRewards hℓ h0 h1).1
  obtain ⟨hc0, hfun, -⟩ := (lengthAveraged_equalRewards hℓ h0 h1).2 c hc
  -- `x = exp c` solves `x ^ 2 + x = 2 e`
  have hx : exp c ^ 2 + exp c = 2 * exp 1 := by
    have : uniformRef true * exp (c * twoLengths true) +
        uniformRef false * exp (c * twoLengths false) = exp 1 := by
      rw [← hc, Fintype.sum_bool]
    simp only [uniformRef, twoLengths, ite_true, Bool.false_eq_true, ite_false, mul_one] at this
    rw [show c * 2 = c + c by ring, exp_add] at this
    nlinarith
  have hsq : √(1 + 8 * exp 1) = 2 * exp c + 1 := by
    rw [show 1 + 8 * exp 1 = (2 * exp c + 1) ^ 2 by nlinarith]
    exact sqrt_sq (by positivity)
  refine ⟨c, hc0, fun β hβ ρ => ⟨?_, fun π hπ0 hπ1 => ?_⟩⟩
  · rw [(hfun β hβ ρ).2, hsq]
    simp only [uniformRef, twoLengths, ite_true]
    rw [exp_sub, show c * 2 = c + c by ring, exp_add]
    have he := exp_pos 1
    field_simp
    nlinarith
  · obtain ⟨-, hopt⟩ := (lengthAveraged_optimum hβ hℓ (fun _ => ρ) h0 h1).2 (ρ - β * c)
      (hfun β hβ ρ).1
    exact (hopt π hπ0 hπ1 fun y hy => by norm_num [uniformRef] at hy).2.1

example : 0.65 < 1 - (√(1 + 8 * exp 1) - 1) / (4 * exp 1) ∧
    1 - (√(1 + 8 * exp 1) - 1) / (4 * exp 1) < 0.66 := by
  have he1 := exp_one_gt_d9
  have he2 := exp_one_lt_d9
  have he : 0 < 4 * exp 1 := by positivity
  have hs1 : 1 + 1.36 * exp 1 < √(1 + 8 * exp 1) := by
    rw [lt_sqrt (by positivity)]
    nlinarith
  have hs2 : √(1 + 8 * exp 1) < 1 + 1.4 * exp 1 := by
    rw [sqrt_lt' (by positivity)]
    nlinarith
  constructor
  · rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ he]
    nlinarith
  · rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ he]
    nlinarith
