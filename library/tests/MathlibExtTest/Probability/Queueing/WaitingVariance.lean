/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Queueing.WaitingVariance
import MathlibExt.Probability.Distributions.ExponentialMoments
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Distributions.Bernoulli

/-! # Checking the variance against a stationary M/M/1 law -/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

private noncomputable abbrev E := expMeasure 1
private noncomputable abbrev B := expMeasure 2
private noncomputable abbrev c := ENNReal.ofReal (1 / 2)
private noncomputable abbrev W : Measure ℝ := c • Measure.dirac 0 + c • E
private instance : IsProbabilityMeasure E := isProbabilityMeasure_expMeasure (by norm_num)
private instance : IsProbabilityMeasure B := isProbabilityMeasure_expMeasure (by norm_num)
private instance : IsProbabilityMeasure W := by
  constructor; simp only [W, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

private lemma nonneg_exp (r : ℝ) : expMeasure r (Iio 0) = 0 := by
  rw [expMeasure]
  change gammaMeasure 1 r {a | a < 0} = 0
  simpa only [ae_iff, not_le] using ae_nonneg_gammaMeasure 1 r

-- The sojourn time is exponential of rate one. The atom at zero in the waiting law
-- is essential to this convolution with the service law of rate two.
private lemma sojourn : (W.prod B).map (fun p : ℝ × ℝ ↦ p.1 + p.2) = E := by
  apply Measure.ext_of_charFun; rw [charFun_map_add_prod_eq_mul]; funext u
  let e := fun x : ℝ ↦ Complex.exp ((inner ℝ x u : ℝ) * Complex.I)
  have integ (M : Measure ℝ) [IsFiniteMeasure M] : Integrable e M :=
    (BoundedContinuousFunction.innerProbChar u).integrable M
  have hc : charFun W u = (1 + charFun E u) / 2 := by
    change (∫ x, e x ∂(c • Measure.dirac 0 + c • E)) = _
    rw [integral_add_measure ((integ _).smul_measure ENNReal.ofReal_ne_top)
      ((integ _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
      integral_dirac]; change _ + c.toReal • charFun E u = _
    simp [e, c, Complex.real_smul]; ring
  simp only [Pi.mul_apply, hc, E, B, charFun_expMeasure (by norm_num : (0 : ℝ) < 2),
    charFun_expMeasure one_pos, Complex.ofReal_one, Complex.ofReal_ofNat]
  have h (a : ℝ) (hp : 0 < a) : (a : ℂ) - u * Complex.I ≠ 0 := by
    intro hn; have := congrArg Complex.re hn; simp at this; linarith
  have h₁ := h 1 one_pos; have h₂ := h 2 (by norm_num); push_cast at h₁ h₂
  field_simp; ring

private lemma lap : ∫ a, exp (-a) ∂E = 1 / 2 := by
  have h := mgf_gammaMeasure_of_lt (a := 1) (r := 1) (t := -1) one_pos one_pos (by norm_num)
  change (∫ a, exp (-a) ∂expMeasure 1) = 1 / 2
  rw [expMeasure]
  norm_num [mgf] at h ⊢
  exact h

private lemma next_wait : (E.prod E).map (fun p : ℝ × ℝ ↦ max 0 (p.1 - p.2)) = W := by
  let F := fun p : ℝ × ℝ ↦ max 0 (p.1 - p.2)
  have hF : Measurable F := by dsimp [F]; fun_prop
  apply Measure.ext_of_Iic; intro t
  rw [Measure.map_apply hF measurableSet_Iic]
  by_cases ht : 0 ≤ t
  · have e : F ⁻¹' Iic t = {p : ℝ × ℝ | p.1 ≤ t + p.2} := by
      ext p; simp only [F, mem_preimage, mem_Iic, max_le_iff, Set.mem_ofPred_eq]; grind
    rw [e, Measure.prod_apply_symm (measurableSet_le (by fun_prop) (by fun_prop))]
    have hn : ∀ᵐ a ∂E, 0 ≤ a := by
      apply ae_iff.mpr; simp only [not_le]; exact nonneg_exp 1
    have eI : ∀ᵐ a ∂E, E ((fun x : ℝ ↦ (x, a)) ⁻¹' {p : ℝ × ℝ | p.1 ≤ t + p.2}) =
        ENNReal.ofReal (1 - exp (-t) * exp (-a)) := by
      filter_upwards [hn] with a ha; change E (Iic (t + a)) = _
      rw [← ofReal_measureReal (measure_ne_top E _), ← cdf_eq_real, cdf_expMeasure_eq one_pos,
        ite_eq_left (add_nonneg ht ha), one_mul, neg_add, Real.exp_add]
    rw [lintegral_congr_ae eI]
    have hi : Integrable (fun a : ℝ ↦ exp (-a)) E := Integrable.of_bound (by fun_prop) 1
      (hn.mono fun a ha ↦ by
        rw [Real.norm_of_nonneg (exp_pos _).le]; exact exp_le_one_iff.mpr (by linarith))
    have hnn : ∀ᵐ a ∂E, 0 ≤ 1 - exp (-t) * exp (-a) := hn.mono fun a ha ↦ by
      rw [← exp_add]; exact sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
    have hi' : Integrable (fun a ↦ 1 - exp (-t) * exp (-a)) E :=
      (integrable_const _).sub (hi.const_mul _)
    rw [← ofReal_integral_eq_lintegral_ofReal hi' hnn,
      integral_sub (integrable_const _) (hi.const_mul _),
      integral_const_mul, lap, integral_const, probReal_univ, one_smul]
    have hEt : E (Iic t) = ENNReal.ofReal (1 - exp (-t)) := by
      rw [← ofReal_measureReal (measure_ne_top E _), ← cdf_eq_real, cdf_expMeasure_eq one_pos,
        ite_eq_left ht, one_mul]
    simp only [W, add_apply, smul_apply, smul_eq_mul, hEt, Measure.dirac_apply' _ measurableSet_Iic,
      indicator_of_mem (mem_Iic.mpr ht), Pi.one_apply, mul_one, c,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [← ENNReal.ofReal_add (by norm_num) (mul_nonneg (by norm_num)
      (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr ht))))]; congr 1; ring
  · have e : F ⁻¹' Iic t = ∅ := by ext p; simp [F, ht]
    rw [e, measure_empty]; symm
    have hEt := measure_mono_null (Iic_subset_Iio.mpr (lt_of_not_ge ht)) (nonneg_exp 1)
    simp [W, Measure.dirac_apply' _ measurableSet_Iic, ht, hEt]

-- Rates λ = 1 and μ = 2 give half utilization. Verify the stationary recursion itself,
-- then compare its first two moments and variance with the explicit mixed waiting law.
example : (∫ x, x ∂W) = 1 / 2 ∧ (∫ x, x ^ 2 ∂W) = 1 ∧ Var[id; W] = 3 / 4 := by
  have station : ((W.prod B).prod E).map
      (fun p : (ℝ × ℝ) × ℝ ↦ max 0 (p.1.1 + p.1.2 - p.2)) = W := by
    let S := fun p : ℝ × ℝ ↦ p.1 + p.2
    have hmap := Measure.map_prod_map (W.prod B) E (f := S) (g := id)
      (by dsimp [S]; fun_prop) measurable_id
    rw [Measure.map_id, show (W.prod B).map S = E from sojourn] at hmap
    calc _ = (E.prod E).map (fun p : ℝ × ℝ ↦ max 0 (p.1 - p.2)) := by
           rw [hmap, Measure.map_map (by fun_prop) (by dsimp [S]; fun_prop)]; rfl
         _ = W := next_wait
  have hB₃ : MemLp id 3 B := by
    apply (integrable_norm_rpow_iff (p := 3) aestronglyMeasurable_id
      (by norm_num) (by norm_num)).mp
    simpa [Real.norm_eq_abs, ← abs_pow] using
      (integrable_pow_expMeasure (by norm_num : (0 : ℝ) < 2) 3).abs
  have m := integral_id_expMeasure (by norm_num : (0 : ℝ) < 2)
  have h := Queueing.mg1_waiting_time_variance B W 1 one_pos (nonneg_exp 2) hB₃
    (by rw [m]; norm_num) (by rw [m]; norm_num) station
  dsimp only at h
  obtain ⟨_, _, _, _, hw, hw₂, hv⟩ := h
  have er : equilibriumResidualMeasure B = B := equilibriumResidualMeasure_expMeasure (by norm_num)
  have m₂ := integral_sq_expMeasure (by norm_num : (0 : ℝ) < 2)
  rw [er, m] at hw
  rw [er, hw, m₂, m] at hw₂
  rw [er, m, m₂] at hv
  norm_num at hw hw₂ hv
  exact ⟨hw, hw₂, hv⟩

private noncomputable def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
private noncomputable abbrev binary := bernoulliMeasure (0 : ℝ) 1 half

-- This service law has the same first two moments as rate-two exponential service, but
-- a smaller third moment. The stationary mean wait stays 1/2; the variance falls to 7/12.
example (wait : Measure ℝ) [IsProbabilityMeasure wait]
    (hs : ((wait.prod binary).prod E).map
      (fun p : (ℝ × ℝ) × ℝ ↦ max 0 (p.1.1 + p.1.2 - p.2)) = wait) :
    (∫ x, x ∂wait) = 1 / 2 ∧ Var[id; wait] = 7 / 12 := by
  have m : ∫ x, x ∂binary = 1 / 2 := by rw [integral_bernoulliMeasure]; norm_num [half]
  have hi : MemLp id 3 binary := (integrable_norm_rpow_iff aestronglyMeasurable_id
    (by norm_num : (3 : ℝ≥0∞) ≠ 0) (by norm_num : (3 : ℝ≥0∞) ≠ ∞)).mp
    (integrable_bernoulliMeasure ..)
  have h := Queueing.mg1_waiting_time_variance binary wait 1 one_pos
    (bernoulliMeasure_apply_of_notMem_of_notMem half measurableSet_Iio (by simp) (by norm_num))
    hi (by rw [m]; norm_num) (by rw [m]; norm_num) hs
  dsimp only at h; obtain ⟨_, _, hr, hr₂, hw, _, hv⟩ := h
  rw [m, integral_bernoulliMeasure] at hr hr₂
  rw [m, hr] at hw; rw [m, hr, hr₂] at hv
  norm_num [half] at hw hv; exact ⟨hw, hv⟩
