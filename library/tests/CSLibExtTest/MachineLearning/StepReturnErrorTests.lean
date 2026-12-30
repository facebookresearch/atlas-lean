/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.StepReturnError
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.NormNum

/-!
# Tests for the errors of n-step returns and λ-returns

* Telescoping: rewards `1`, true values `2` and approximate values `2` with `γ = 1/2` give the
  two-step return `1 + 1/2 + 2/4 = 2`, the true value.
* `γ = 1/2`, `w = 1`, `B = 1`, `v = 0`: `M_1 = 5/4`, `M_2 = 21/16`, `M_∞ = 4/3`; the errors
  increase with the number of steps, `M_2` is strictly above `M_1`, and `M(1/2) = 53/45 < 5/4`.
* Zero noises and value errors (`w = v = 0`) with `γ = 1/2` and `B = 1`: the one-step return has
  the mean squared error `1/4`, and the `λ`-return with `λ = 1/2` has the limit `1/9`.
* Independent fair signs as noises and value errors (`w = v = 1`) with `γ = 1/2` and `B = 0`: all
  the hypotheses of the last item on mean squared errors hold.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Cslib.MachineLearning.StepReturnError

/-! ### Telescoping -/

-- Rewards `1`, true values `2` and approximate values `2`: the noises and errors vanish, and the
-- two-step return is the true value.
example : ∑ t ∈ range 2, (1 / 2 : ℝ) ^ t * (fun (_ : ℕ) (_ : Unit) ↦ (1 : ℝ)) t () +
      (1 / 2) ^ 2 * (fun (_ : ℕ) (_ : Unit) ↦ (2 : ℝ)) 2 () -
      (fun (_ : ℕ) (_ : Unit) ↦ (2 : ℝ)) 0 () =
    stepError (1 / 2) 0 (fun _ _ ↦ 0) (fun _ _ ↦ 0) 2 () :=
  (stepError_eq (1 / 2) 0 (fun _ _ ↦ 0) (fun _ _ ↦ 0)).1 (fun _ _ ↦ 1) (fun _ _ ↦ 2)
    (fun _ _ ↦ 2) (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) 2 ()

/-! ### The formulas -/

-- `M_1 = 5/4`, `M_2 = 21/16`, `M_∞ = 4/3`.
example : stepMSE (1 / 2) 1 0 1 1 = 5 / 4 ∧ stepMSE (1 / 2) 1 0 1 2 = 21 / 16 ∧
    (1 : ℝ) / (1 - (1 / 2) ^ 2) = 4 / 3 := by
  norm_num [stepMSE]

-- The errors increase with the number of steps, and `M_2` is strictly above `min(M_1, M_∞)`.
example : Monotone (stepMSE (1 / 2) 1 0 1) ∧
    min (stepMSE (1 / 2) 1 0 1 1) (1 / (1 - (1 / 2) ^ 2)) < stepMSE (1 / 2) 1 0 1 2 := by
  obtain ⟨-, hmono, -, -, hstrict, -, -⟩ :=
    stepMSE_ge (γ := 1 / 2) (by norm_num) (by norm_num) 1 0 1
  exact ⟨hmono (by norm_num), hstrict (by norm_num) (by norm_num) 2 le_rfl⟩

-- `M(1/2) = 53/45`, below `M_1 = 5/4`, and some `λ` in `(0, 1)` beats every number of steps.
example : lambdaMSE (1 / 2) (1 / 2) 1 0 1 = 53 / 45 ∧
    ∃ l ∈ Set.Ioo (0 : ℝ) 1, ∀ n, 1 ≤ n → lambdaMSE (1 / 2) l 1 0 1 < stepMSE (1 / 2) 1 0 1 n := by
  refine ⟨by norm_num [lambdaMSE], ?_⟩
  exact exists_lambda_lt (by norm_num) (by norm_num) one_pos le_rfl (Or.inl one_ne_zero)

-- For `γ = 0`: no reward gives `B² + v`; one step or more, and every `λ`, give `w`.
example (w v B l : ℝ) : stepMSE 0 w v B 0 = B ^ 2 + v ∧ stepMSE 0 w v B 1 = w ∧
    stepMSE 0 w v B 3 = w ∧ lambdaMSE 0 l w v B = w := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [stepMSE, lambdaMSE]

/-! ### Mean squared errors -/

-- Zero noises and value errors on a one-point space.
private theorem zero_model :
    (∀ t, MemLp ((fun (_ : ℕ) (_ : Unit) ↦ (0 : ℝ)) t) 2 (Measure.dirac ())) ∧
    (∀ t, ∫ ω, (fun (_ : ℕ) (_ : Unit) ↦ (0 : ℝ)) t ω ∂(Measure.dirac ()) = 0) ∧
    (∀ s t, ∫ ω, (fun (_ : ℕ) (_ : Unit) ↦ (0 : ℝ)) s ω *
      (fun (_ : ℕ) (_ : Unit) ↦ (0 : ℝ)) t ω ∂(Measure.dirac ()) = if s = t then 0 else 0) := by
  refine ⟨fun t ↦ MemLp.zero', fun t ↦ by simp, fun s t ↦ by simp⟩

-- The one-step return has the mean squared error `1/4`, and the `λ`-return with `λ = 1/2` has the
-- limit `1/9`.
example : ∫ ω, stepError (1 / 2) 1 (fun _ _ ↦ 0) (fun _ _ ↦ 0) 1 ω ^ 2 ∂(Measure.dirac ()) =
      1 / 4 ∧
    Tendsto (fun T ↦ ∫ ω, lambdaError (1 / 2) (1 / 2) 1 (fun _ _ ↦ 0) (fun _ _ ↦ 0) T ω ^ 2
      ∂(Measure.dirac ())) atTop (𝓝 (1 / 9)) := by
  obtain ⟨hL, h0, hc⟩ := zero_model
  have h := integral_sq_stepError (μ := Measure.dirac ()) (w := 0) (v := 0) hL hL h0 h0 hc hc
    (fun s t ↦ by simp) (γ := 1 / 2) (by norm_num) (by norm_num) 1
  refine ⟨by rw [h.1]; norm_num [stepMSE], ?_⟩
  have := h.2.2.1 (1 / 2) (by norm_num) (by norm_num)
  convert this using 2
  norm_num [lambdaMSE]

-- A fair coin.
private noncomputable def fair : Measure Bool :=
  (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false

private instance : IsProbabilityMeasure fair :=
  ⟨by simp [fair, ENNReal.inv_two_add_inv_two]⟩

-- Independent fair coins, two for each step.
private noncomputable def signs : Measure (ℕ × Bool → Bool) :=
  Measure.infinitePi fun _ ↦ fair

-- The sign of the coin of kind `k` at step `t`.
private noncomputable def sign (k : Bool) (t : ℕ) (ω : ℕ × Bool → Bool) : ℝ :=
  if ω (t, k) then 1 else -1

-- The signs are square integrable, centered and uncorrelated, of variance `1`.
private theorem signs_model :
    IsProbabilityMeasure signs ∧
    (∀ k t, MemLp (sign k t) 2 signs) ∧ (∀ k t, ∫ ω, sign k t ω ∂signs = 0) ∧
    (∀ k s t, ∫ ω, sign k s ω * sign k t ω ∂signs = if s = t then 1 else 0) ∧
    ∀ s t, ∫ ω, sign true s ω * sign false t ω ∂signs = 0 := by
  have hP : IsProbabilityMeasure signs := by unfold signs; infer_instance
  have hf : Measurable fun b : Bool ↦ (if b then (1 : ℝ) else -1) := measurable_of_countable _
  have hm : ∀ k t, Measurable (sign k t) := fun k t ↦ hf.comp (measurable_pi_apply (t, k))
  have hbd : ∀ k t ω, ‖sign k t ω‖ ≤ 1 := fun k t ω ↦ by
    unfold sign; split_ifs <;> simp
  have h0 : ∀ k t, ∫ ω, sign k t ω ∂signs = 0 := fun k t ↦ by
    have h := (measurePreserving_eval_infinitePi
      (fun _ : ℕ × Bool ↦ fair) (t, k)).map_eq
    have h1 : ∫ ω, sign k t ω ∂signs =
        ∫ b, (if b then (1 : ℝ) else -1) ∂fair := by
      rw [← h, integral_map (measurable_pi_apply _).aemeasurable hf.aestronglyMeasurable]
      rfl
    rw [h1, fair, integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
        ((integrable_dirac (by simp)).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp
  have hind : iIndepFun (fun (i : ℕ × Bool) (ω : ℕ × Bool → Bool) ↦
      (if ω i then (1 : ℝ) else -1)) signs :=
    iIndepFun_infinitePi (fun _ ↦ hf)
  have hne : ∀ k k' s t, (s, k) ≠ (t, k') → ∫ ω, sign k s ω * sign k' t ω ∂signs = 0 :=
    fun k k' s t h ↦ by
      have h1 := (hind.indepFun h).integral_mul_eq_mul_integral
        (hm k s).aestronglyMeasurable (hm k' t).aestronglyMeasurable
      have h2 := h0 k s
      simp only [Pi.mul_apply] at h1
      unfold sign at h2 ⊢
      rw [h1, h2, zero_mul]
  refine ⟨hP, fun k t ↦ MemLp.of_bound (hm k t).aestronglyMeasurable 1
    (Eventually.of_forall (hbd k t)), h0, fun k s t ↦ ?_, fun s t ↦ hne _ _ _ _ (by simp)⟩
  split_ifs with h
  · subst h
    have : ∀ ω, sign k s ω * sign k s ω = 1 := fun ω ↦ by unfold sign; split_ifs <;> norm_num
    simp [this]
  · exact hne _ _ _ _ (by simp [h])

-- With independent fair signs as noises and value errors (`w = v = 1`), `γ = 1/2` and `B = 0`, some
-- `λ` strictly between `0` and `1` is better than every positive number of steps.
example : ∃ l ∈ Set.Ioo (0 : ℝ) 1, ∀ n, 1 ≤ n → lambdaMSE (1 / 2) l 1 1 0 <
    ∫ ω, stepError (1 / 2) 0 (sign true) (sign false) n ω ^ 2 ∂signs := by
  obtain ⟨hP, hL, h0, hc, hx⟩ := signs_model
  obtain ⟨l, hl, -, h⟩ := (integral_sq_stepError (hL true) (hL false) (h0 true) (h0 false)
    (hc true) (hc false) hx (γ := 1 / 2) (by norm_num) (by norm_num) 0).2.2.2 (by norm_num) one_pos
    (Or.inr one_pos)
  exact ⟨l, hl, h⟩

end Cslib.MachineLearning.StepReturnError
