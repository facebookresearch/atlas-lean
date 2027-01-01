/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.StochasticApproximation.AveragedIterates
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.NormNum

/-!
# Tests for averaged iterates

* In `ℝ` with `A = 1`, `b = 0`, `η = 1/2` and no noise, starting from `1`: the iterates are
  `(1/2)^t`, the average of the first two is `3/4`, and the identity gives `(1 - 1/4) / 1`.
* In `ℝ` with `A = 1`, `b = 0`, `η = 1/2`, independent fair signs as noises (`σ = 1`), starting from
  `1`: all the hypotheses of both theorems hold. The average of `n` iterates has a root mean square
  of at most `1/√n + R/(n/2)`, where `R` is that of `x_0 - x_n`; the mean square of the last iterate
  is at most `(1/2)^(2n) + 1/3` and tends to `1/3`.
-/

@[expose] public section

namespace Cslib.MachineLearning.StochasticApproximation.AveragedIteratesTests

open Finset MeasureTheory ProbabilityTheory Filter Topology
open Cslib.MachineLearning.StochasticApproximation.AveragedIterates

-- No noise: the identity with exact numbers.
example : (ContinuousLinearMap.id ℝ ℝ) ((2 : ℝ)⁻¹ • ∑ t ∈ range 2, (1 / 2 : ℝ) ^ t - 0) = 3 / 4 ∧
    (ContinuousLinearMap.id ℝ ℝ) ((2 : ℝ)⁻¹ • ∑ t ∈ range 2, (1 / 2 : ℝ) ^ t - 0) =
      ((1 / 2 : ℝ) * 2)⁻¹ • ((1 / 2 : ℝ) ^ 0 - (1 / 2) ^ 2) -
        (2 : ℝ)⁻¹ • ∑ _t ∈ range 2, (0 : ℝ) := by
  have h := (averaged_iterates (μ := (Measure.dirac () : Measure Unit))
    (ContinuousLinearMap.id ℝ ℝ) (b := 0) (xstar := 0) (by simp) (η := 1 / 2)).1
    (fun t => (1 / 2 : ℝ) ^ t) (fun _ => 0) (fun t => by simp [pow_succ]; ring)
    (by norm_num) 2 (by norm_num)
  push_cast at h
  refine ⟨?_, h⟩
  norm_num [sum_range_succ]

/-! ### Independent fair signs as noises -/

-- A fair coin.
private noncomputable def fair : Measure Bool :=
  (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false

private instance : IsProbabilityMeasure fair :=
  ⟨by simp [fair, ENNReal.inv_two_add_inv_two]⟩

-- Independent fair coins, one for each step.
private noncomputable def signs : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ ↦ fair

private instance : IsProbabilityMeasure signs := by unfold signs; infer_instance

-- The sign of the coin at step `t`.
private noncomputable def sign (t : ℕ) (ω : ℕ → Bool) : ℝ :=
  if ω t then 1 else -1

-- The signs are square integrable and uncorrelated, of mean `0` and variance `1`.
private theorem signs_model : (∀ t, MemLp (sign t) 2 signs) ∧ (∀ t, ∫ ω, sign t ω ∂signs = 0) ∧
    ∀ s t, ∫ ω, sign s ω * sign t ω ∂signs = if s = t then 1 else 0 := by
  have hf : Measurable fun b : Bool ↦ (if b then (1 : ℝ) else -1) := measurable_of_countable _
  have hm : ∀ t, Measurable (sign t) := fun t ↦ hf.comp (measurable_pi_apply t)
  have hbd : ∀ t ω, ‖sign t ω‖ ≤ 1 := fun t ω ↦ by unfold sign; split_ifs <;> simp
  have h0 : ∀ t, ∫ ω, sign t ω ∂signs = 0 := fun t ↦ by
    have h := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ fair) t).map_eq
    have h1 : ∫ ω, sign t ω ∂signs = ∫ b, (if b then (1 : ℝ) else -1) ∂fair := by
      rw [← h, integral_map (measurable_pi_apply _).aemeasurable hf.aestronglyMeasurable]
      rfl
    rw [h1, fair, integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
        ((integrable_dirac (by simp)).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp
  have hind : iIndepFun (fun (t : ℕ) (ω : ℕ → Bool) ↦ (if ω t then (1 : ℝ) else -1)) signs :=
    iIndepFun_infinitePi (fun _ ↦ hf)
  refine ⟨fun t ↦ MemLp.of_bound (hm t).aestronglyMeasurable 1 (Eventually.of_forall (hbd t)), h0,
    fun s t ↦ ?_⟩
  split_ifs with h
  · subst h
    have : ∀ ω, sign s ω * sign s ω = 1 := fun ω ↦ by unfold sign; split_ifs <;> norm_num
    simp [this]
  · have h1 := (hind.indepFun h).integral_mul_eq_mul_integral
      (hm s).aestronglyMeasurable (hm t).aestronglyMeasurable
    have h2 := h0 s
    simp only [Pi.mul_apply] at h1
    unfold sign at h2 ⊢
    rw [h1, h2, zero_mul]

-- The iterates `x_{t+1} = x_t - (1/2) (x_t + ξ_t)` with the signs as noises, from `x_0 = 1`.
private noncomputable def iter : ℕ → (ℕ → Bool) → ℝ
  | 0, _ => 1
  | t + 1, ω => iter t ω - (1 / 2 : ℝ) • (iter t ω - 0 + sign t ω)

private theorem iter_memLp : ∀ t, MemLp (iter t) 2 signs
  | 0 => memLp_const 1
  | t + 1 => (iter_memLp t).sub
      ((((iter_memLp t).sub (memLp_const 0)).add (signs_model.1 t)).const_smul (1 / 2 : ℝ))

-- An iterate is uncorrelated with the present and the later noises.
private theorem integral_iter_mul_sign : ∀ t u, t ≤ u → ∫ ω, iter t ω * sign u ω ∂signs = 0
  | 0, u, _ => by simp [iter, signs_model.2.1 u]
  | t + 1, u, h => by
    have h1 := integral_iter_mul_sign t u (by omega)
    have h2 := signs_model.2.2 t u
    rw [ite_eq_right (by omega)] at h2
    have e : ∀ ω, iter (t + 1) ω * sign u ω =
        (1 / 2 : ℝ) * (iter t ω * sign u ω) - (1 / 2 : ℝ) * (sign t ω * sign u ω) := fun ω ↦ by
      simp only [iter, smul_eq_mul]; ring
    simp only [e]
    have i1 : Integrable (fun ω ↦ (1 / 2 : ℝ) * (iter t ω * sign u ω)) signs :=
      ((iter_memLp t).integrable_mul (signs_model.1 u)).const_mul _
    have i2 : Integrable (fun ω ↦ (1 / 2 : ℝ) * (sign t ω * sign u ω)) signs :=
      ((signs_model.1 t).integrable_mul (signs_model.1 u)).const_mul _
    rw [integral_sub i1 i2, integral_const_mul, integral_const_mul, h1, h2]
    simp

private theorem integral_sq_sign (t : ℕ) : ∫ ω, ‖sign t ω‖ ^ 2 ∂signs = 1 ^ 2 := by
  have : ∀ ω, ‖sign t ω‖ ^ 2 = 1 := fun ω ↦ by unfold sign; split_ifs <;> simp
  simp only [this]
  simp

-- The average of `n` iterates: all the hypotheses on the mean square hold, with `σ = 1`.
example (n : ℕ) (hn : 1 ≤ n) :
    √(∫ ω, ‖(ContinuousLinearMap.id ℝ ℝ) ((n : ℝ)⁻¹ • ∑ t ∈ range n, iter t ω - 0)‖ ^ 2 ∂signs) ≤
      1 / √n + √(∫ ω, ‖iter 0 ω - iter n ω‖ ^ 2 ∂signs) / (1 / 2 * n) := by
  refine (averaged_iterates (μ := signs) (ContinuousLinearMap.id ℝ ℝ) (b := 0) (xstar := 0)
    (by simp) (η := 1 / 2)).2 iter sign (fun t ω ↦ rfl) (by norm_num) n hn 1 _ zero_le_one
    (Real.sqrt_nonneg _) (fun t _ ↦ signs_model.1 t) (fun s _ t _ hst ↦ ?_)
    (fun t _ ↦ (integral_sq_sign t).le) ((iter_memLp 0).sub (iter_memLp n)) ?_
  · have h := signs_model.2.2 s t
    rw [ite_eq_right hst] at h
    simpa [mul_comm] using h
  · rw [Real.sq_sqrt (integral_nonneg fun ω ↦ by positivity)]

-- The last iterate: its mean square is at most `(1/2)^(2n) + 1/3` and tends to `1/3`.
example : (∀ n, ∫ ω, ‖iter n ω - 0‖ ^ 2 ∂signs ≤ (1 / 2 : ℝ) ^ (2 * n) + 1 / 3) ∧
    Tendsto (fun n ↦ ∫ ω, ‖iter n ω - 0‖ ^ 2 ∂signs) atTop (𝓝 (1 / 3)) := by
  have h := constant_step_iterate (μ := signs) (ContinuousLinearMap.id ℝ ℝ) (b := 0) (xstar := 0)
    (by simp) (η := 1 / 2) iter sign (fun t ω ↦ rfl) (iter_memLp 0) signs_model.1 fun t ↦ ?_
  · refine ⟨fun n ↦ (h.1 (1 / 2) 1 (by norm_num) (by norm_num) (fun v ↦ ?_)
      (fun t ↦ (integral_sq_sign t).le) n).trans_eq ?_, ?_⟩
    · simp only [ContinuousLinearMap.id_apply, smul_eq_mul, Real.norm_eq_abs]
      rw [show v - 1 / 2 * v = 1 / 2 * v by ring, abs_mul]
      norm_num
    · simp [iter]
      norm_num
    · convert (h.2 1 1 (fun v ↦ by simp) (by norm_num) (by norm_num) integral_sq_sign).1 using 2
      norm_num
  · have h1 := integral_iter_mul_sign t t le_rfl
    have e : ∀ ω, inner ℝ ((iter t ω - 0) - (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ ℝ)
        (iter t ω - 0)) (sign t ω) = (1 / 2 : ℝ) * (iter t ω * sign t ω) := fun ω ↦ by
      simp; ring
    simp only [e]
    rw [integral_const_mul, h1, mul_zero]

end Cslib.MachineLearning.StochasticApproximation.AveragedIteratesTests
