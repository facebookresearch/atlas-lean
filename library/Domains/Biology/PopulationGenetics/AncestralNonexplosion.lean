/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.AncestralJumpStream
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Data.Nat.Choose.Cast
import Domains.Biology.Dynamics.StochasticCRNNonExplosion

/-!
# Nonexplosion of the killed ancestral graph
-/

@[expose] public section

namespace WantedExt.Biology.KilledAncestralSelectionGraphWanted

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
open WantedExt.Biology.MoranGraphicalRepresentationWanted (Channel)

noncomputable section

variable (σ ϑ : ℝ≥0) (ν : Fin 2 → ℝ≥0)

-- A bound using only the fastest possible clock at each step would give a summable
-- sequence of mean holding times. The weight below also accounts for the downward jumps.
private def weight : State → ℝ≥0
  | none => 1
  | some k => 2 ^ k

private lemma one_le_weight (x : State) : 1 ≤ weight x := by
  cases x with
  | none => exact le_rfl
  | some k => exact one_le_pow₀ (by norm_num : (1 : ℝ≥0) ≤ 2)

private def tilt := (3 + 10 * (σ : ℝ)) ^ 2

private lemma tilt_pos : 0 < tilt σ := by unfold tilt; positivity

private def discount (t : ℝ) := ENNReal.ofReal (Real.exp (-tilt σ * t))

@[fun_prop] private lemma measurable_discount : Measurable (discount σ) := by
  unfold discount
  fun_prop

private lemma discount_add (t u : ℝ) :
    discount σ (t + u) = discount σ t * discount σ u := by
  simp only [discount, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion.JumpHold in
/-- For `r > 0` and `σ ≥ 0`, division of a unit exponential by `r` reduces the discounted
clock integral to `lintegral_exp_neg_mul_expMeasure_one` at `tilt σ / r`. -/
private lemma clock_transform {r : ℝ} (hr : 0 < r) :
    (∫⁻ t, discount σ t ∂expMeasure r) = ENNReal.ofReal (r / (r + tilt σ)) := by
  have hu := isProbabilityMeasure_expMeasure (one_pos : (0 : ℝ) < 1)
  have hr' := isProbabilityMeasure_expMeasure hr
  have hm : Measurable (fun t : ℝ => t / r) := by fun_prop
  have he : (expMeasure 1).map (fun t => t / r) = expMeasure r := by
    refine Measure.ext_of_Iic _ _ fun x => ?_
    rw [Measure.map_apply hm measurableSet_Iic,
      show (fun t => t / r) ⁻¹' Set.Iic x = Set.Iic (x * r) from
        Set.ext fun _ => div_le_iff₀ hr,
      ← ofReal_cdf, ← ofReal_cdf, cdf_expMeasure_eq one_pos, cdf_expMeasure_eq hr,
      one_mul, mul_comm x r]
    simp only [mul_nonneg_iff_of_pos_left hr]
  rw [← he, lintegral_map (measurable_discount σ) hm]
  have hc := tilt_pos σ
  convert lintegral_exp_neg_mul_expMeasure_one (div_nonneg hc.le hr.le) using 1
  · congr 1
    funext t
    unfold discount
    ring_nf
  · congr 1
    field_simp

private lemma drift (k : ℕ) :
    ((∑ e, ancestralChannelRate σ ϑ ν k e * weight (ancestralTarget k e) : ℝ≥0) : ℝ) ≤
      3 / 4 * (↑(totalRate σ ϑ ν k) + tilt σ) * (weight (some k) : ℝ) := by
  cases k with
  | zero =>
    rw [sum_rate_target, totalRate_eq]
    simp only [Nat.cast_zero, zero_mul, zero_add, Nat.choose_zero_succ, add_zero,
      NNReal.coe_zero]
    have := tilt_pos σ
    positivity
  | succ j =>
    rw [sum_rate_target, totalRate_eq]
    simp only [weight, Nat.add_sub_cancel, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast,
      NNReal.coe_pow, NNReal.coe_ofNat, NNReal.coe_one]
    let k := ((j + 1 : ℕ) : ℝ)
    let b := k * σ
    let d := ((j + 1).choose 2 : ℝ) + k * ϑ * ν 1
    let a := k * ϑ * ν 0
    have hk : 0 ≤ k := by unfold k; positivity
    have hd : k * (k - 1) / 2 ≤ d := by
      unfold d
      rw [Nat.cast_choose_two]
      exact le_add_of_nonneg_right (by positivity)
    have ha : 0 ≤ a := by unfold a; positivity
    have h : 2 * b + d / 2 + a / 2 ≤ 3 / 4 * (b + d + a + tilt σ) := by
      unfold b tilt
      nlinarith [sq_nonneg (k - (1 + 10 * (σ : ℝ))), σ.coe_nonneg]
    have hj := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (2 : ℝ) ^ (j + 1))
    have hkill := mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      (n := j)) ha
    change b * 2 ^ (j + 1 + 1) + d * 2 ^ j + a * 1 ≤
      3 / 4 * (b + d + a + tilt σ) * 2 ^ (j + 1)
    simp only [pow_succ] at hj ⊢
    linarith

private lemma mark_average {k : ℕ} (h : totalRate σ ϑ ν k ≠ 0) :
    (∫⁻ m, (weight m.target : ℝ≥0∞) ∂markLaw σ ϑ ν (some k)) =
      ((∑ e, ancestralChannelRate σ ϑ ν k e * weight (ancestralTarget k e) : ℝ≥0) : ℝ≥0∞) /
        totalRate σ ϑ ν k := by
  rw [markLaw, ite_eq_right h, lintegral_finsetSum_measure, ← ENNReal.coe_div h,
    Finset.sum_div, ENNReal.ofNNReal_finsetSum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, Mark.target, ← ENNReal.coe_div h,
    ← ENNReal.coe_mul, div_mul_eq_mul_div]

private lemma step_bound (x : State) :
    (∫⁻ z, discount σ z.1 * (weight z.2.target : ℝ≥0∞) ∂markedStep σ ϑ ν x) ≤
      ENNReal.ofReal (3 / 4) * weight x := by
  have hm : Measurable (fun m : Mark => (weight m.target : ℝ≥0∞)) := Measurable.of_discrete
  rw [markedStep, lintegral_prod_mul (measurable_discount σ).aemeasurable hm.aemeasurable,
    clock_transform σ (clockRate_pos σ ϑ ν x)]
  have idle : ENNReal.ofReal (1 / (1 + tilt σ)) ≤ ENNReal.ofReal (3 / 4) := by
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ (by have := tilt_pos σ; positivity)]
    unfold tilt
    nlinarith [σ.coe_nonneg]
  cases x with
  | none =>
    rw [clockRate, markLaw, lintegral_dirac, Mark.target]
    exact mul_le_mul_left idle _
  | some k =>
    rw [clockRate]
    split
    · rename_i h
      rw [markLaw, ite_eq_left h, lintegral_dirac, Mark.target]
      exact mul_le_mul_left idle _
    · rename_i h
      have hr : 0 < (totalRate σ ϑ ν k : ℝ) := by exact_mod_cast pos_of_ne_zero h
      have ht := tilt_pos σ
      rw [mark_average σ ϑ ν h, ← ENNReal.coe_div h, ENNReal.coe_nnreal_eq,
        ← ENNReal.ofReal_mul (by positivity), ENNReal.coe_nnreal_eq,
        ← ENNReal.ofReal_mul (by positivity), NNReal.coe_div]
      apply ENNReal.ofReal_le_ofReal
      rw [div_mul_div_comm, mul_comm (↑(totalRate σ ϑ ν k) + tilt σ),
        mul_div_mul_left _ _ hr.ne', div_le_iff₀ (add_pos hr (tilt_pos σ))]
      exact (drift σ ϑ ν k).trans_eq (by ring)

private def discountedCount (n j : ℕ) (ω : JumpStream) :=
  discount σ (jumpTime ω j) * (weight (embeddedState n ω j) : ℝ≥0∞)

@[fun_prop] private lemma measurable_discountedCount (n j : ℕ) :
    Measurable (discountedCount σ n j) :=
  ((measurable_discount σ).comp (measurable_jumpTime j)).mul
    ((measurable_of_countable (fun x => (weight x : ℝ≥0∞))).comp (measurable_embeddedState n j))

private lemma moment_step (n j : ℕ) :
    (∫⁻ ω, discountedCount σ n (j + 1) ω ∂jumpLaw σ ϑ ν n) ≤
      ENNReal.ofReal (3 / 4) * ∫⁻ ω, discountedCount σ n j ω ∂jumpLaw σ ϑ ν n := by
  let f := fun z : (Fin j → ℝ × Mark) × (ℝ × Mark) =>
    discount σ (∑ i, (z.1 i).1) * (discount σ z.2.1 * (weight z.2.2.target : ℝ≥0∞))
  have hw : Measurable (fun m : Mark => (weight m.target : ℝ≥0∞)) := Measurable.of_discrete
  have hf : Measurable f := by
    unfold f
    exact (measurable_discount σ |>.comp (by fun_prop)).mul
      (((measurable_discount σ).comp (by fun_prop)).mul (hw.comp (by fun_prop)))
  have he (ω : MarkedStream) : discountedCount σ n (j + 1) (forgetMarks ω) =
      f (fun i => ω i, ω j) := by
    simp only [discountedCount, embeddedState, jumpTime, Finset.sum_range_succ,
      discount_add, forgetMarks, mul_assoc, f]
    rw [Fin.sum_univ_eq_sum_range (fun i => (ω i).1)]
  rw [jumpLaw, lintegral_map (measurable_discountedCount σ n (j + 1)) measurable_forgetMarks,
    lintegral_map (measurable_discountedCount σ n j) measurable_forgetMarks,
    ← lintegral_const_mul _ (show Measurable (fun ω => discountedCount σ n j (forgetMarks ω))
      by fun_prop)]
  simp_rw [he]
  rw [lintegral_markedLaw σ ϑ ν n j hf]
  refine lintegral_mono fun ω => ?_
  dsimp only [f]
  have hm : Measurable (fun z : ℝ × Mark => discount σ z.1 * (weight z.2.target : ℝ≥0∞)) :=
    ((measurable_discount σ).comp measurable_fst).mul (hw.comp measurable_snd)
  rw [lintegral_const_mul _ hm]
  refine (mul_le_mul_right (step_bound σ ϑ ν _) _).trans_eq ?_
  rw [current_eq, discountedCount, jumpTime, Fin.sum_univ_eq_sum_range (fun i => (ω i).1)]
  change discount σ _ * (_ * _) = _ * (discount σ (∑ i ∈ Finset.range j, (ω i).1) * _)
  exact mul_left_comm ..

private lemma moment_bound (n j : ℕ) :
    (∫⁻ ω, discountedCount σ n j ω ∂jumpLaw σ ϑ ν n) ≤
      ENNReal.ofReal (3 / 4) ^ j * weight (some n) := by
  induction j with
  | zero => simp [discountedCount, jumpTime, embeddedState, discount]
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    exact (moment_step σ ϑ ν n j).trans (mul_le_mul_right ih _)

/-- For every initial count `n` and nonnegative rates and mutation weights, event times
under `jumpLaw` almost surely tend to infinity. This includes the idle steps after absorption. -/
theorem jumpLaw_nonexplosion (n : ℕ) :
    ∀ᵐ ω ∂jumpLaw σ ϑ ν n, Tendsto (jumpTime ω) atTop atTop := by
  have hρ : ENNReal.ofReal (3 / 4) < 1 := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos]
    norm_num
  have hs : (∫⁻ ω, ∑' j, discountedCount σ n j ω ∂jumpLaw σ ϑ ν n) ≠ ∞ := by
    rw [lintegral_tsum (fun j => (measurable_discountedCount σ n j).aemeasurable)]
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum (f := fun j =>
      ∫⁻ ω, discountedCount σ n j ω ∂jumpLaw σ ϑ ν n) (g := fun j =>
        ENNReal.ofReal (3 / 4) ^ j * weight (some n)) (moment_bound σ ϑ ν n))
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hρ).ne') ENNReal.coe_ne_top
  filter_upwards [ae_lt_top (by fun_prop) hs] with ω hω
  have ht := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  rw [tendsto_atTop]
  intro b
  have hb : 0 < discount σ b := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  filter_upwards [ht.eventually (gt_mem_nhds hb)] with j hj
  by_contra! h
  have hd : discount σ b ≤ discount σ (jumpTime ω j) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left h.le (neg_nonpos.mpr (tilt_pos σ).le)))
  exact hj.not_ge (hd.trans (le_mul_of_one_le_right'
    (by exact_mod_cast one_le_weight (embeddedState n ω j))))

end
end WantedExt.Biology.KilledAncestralSelectionGraphWanted
