/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.HyperbolicMotions.Competitor
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Renormalization on the half-line

Let `L` be a finite family of continuous linear maps between finite-dimensional real
inner product spaces with a `Shift L`. Fix any initial point `x` and a velocity `v` with
`L i v ≠ 0` for each `i`. We find a radius `R > 0`, a common lower bound `G` on the
potential for all controls in the closed ball of radius `R`, and a control in that ball
whose kinetic term plus the integral of the excess over `G` on `(0,∞)` is below `R² / 2`.
-/

noncomputable section

open MeasureTheory Real Filter Set
open scoped ENNReal Topology

namespace HyperbolicMotions

private lemma reciprocal_lower {r b h : ℝ} (hb : 0 < b) (hh : 0 ≤ h) (hr : r ≤ b + h) :
    ENNReal.ofReal b⁻¹ ≤ (ENNReal.ofReal r)⁻¹ + ENNReal.ofReal (2 * h / b ^ 2) := by
  refine le_trans ?_ (add_le_add_left (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hr)) _)
  rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_add (by positivity)
    (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  field_simp
  nlinarith

private lemma reciprocal_upper {r b h : ℝ} (hb : 0 < b) (hh : 0 ≤ h) (hr : b - h ≤ r)
    (hsmall : 2 * h ≤ b) :
    (ENNReal.ofReal r)⁻¹ ≤ ENNReal.ofReal b⁻¹ + ENNReal.ofReal (2 * h / b ^ 2) := by
  have hp : 0 < b - h := by linarith
  refine le_trans (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hr)) ?_
  rw [← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hsmall hh]

variable {ι E F : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private def reference (L : ι → F →L[ℝ] E) (v : F) (t : ℝ) : ℝ≥0∞ :=
  if 1 < t then ∑ i, ENNReal.ofReal (t * ‖L i v‖)⁻¹ else 0

private def majorant (L : ι → F →L[ℝ] E) (v : F) (t : ℝ) : ℝ≥0∞ :=
  if 1 < t then ∑ i, ENNReal.ofReal (4 * ‖L i‖ / ‖L i v‖ ^ 2 * t ^ (-(3 : ℝ) / 2)) else 0

variable (L : ι → F →L[ℝ] E) (v : F)

private lemma meas_reference : Measurable (reference L v) := by
  unfold reference
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

private lemma meas_majorant : Measurable (majorant L v) := by
  unfold majorant
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

private lemma ref_le (t : ℝ) : reference L v t ≤ ∑ i, ENNReal.ofReal (‖L i v‖)⁻¹ := by
  unfold reference
  split_ifs with ht
  · refine Finset.sum_le_sum fun i _ ↦ ENNReal.ofReal_le_ofReal ?_
    by_cases h : L i v = 0
    · simp [h]
    exact inv_anti₀ (norm_pos_iff.mpr h) (le_mul_of_one_le_left (norm_nonneg _) ht.le)
  · exact bot_le

private lemma majorant_finite : ∫⁻ t in Ioi 0, majorant L v t < ∞ := by
  refine lt_of_le_of_lt (lintegral_mono_set (subset_univ _)) ?_
  let f (i : ι) (t : ℝ) := ENNReal.ofReal (4 * ‖L i‖ / ‖L i v‖ ^ 2 * t ^ (-(3 : ℝ) / 2))
  have eq : majorant L v = (Ioi 1).indicator fun t ↦ ∑ i, f i t := by
    ext t
    simp [majorant, indicator, f]
  rw [eq, Measure.restrict_univ, lintegral_indicator measurableSet_Ioi,
    lintegral_finsetSum _ (fun i _ ↦ by unfold f; fun_prop)]
  exact ENNReal.sum_lt_top.mpr fun i _ ↦ ((integrableOn_Ioi_rpow_of_lt
    (by norm_num : -(3 : ℝ) / 2 < -1) zero_lt_one).const_mul _).lintegral_lt_top

private lemma scale_eq {t d : ℝ} (ht : 0 < t) (hd : 0 < d) (l R : ℝ) :
    2 * (2 * l * R * √t) / (t * d) ^ 2 = R * (4 * l / d ^ 2 * t ^ (-(3 : ℝ) / 2)) := by
  have h : t ^ (-(3 : ℝ) / 2) = √t / t ^ 2 := by
    rw [sqrt_eq_rpow, show -(3 : ℝ) / 2 = 1 / 2 - (2 : ℕ) by norm_num,
      Real.rpow_sub ht, Real.rpow_natCast]
  rw [h]
  field_simp
  ring

variable [FiniteDimensional ℝ F] {v x : F} {R t : ℝ} {u : Control F}

private lemma deviation (M : F →L[ℝ] E) (hx : ‖x‖ ≤ R) (hu : ‖u‖ ≤ R) (ht : 1 < t) :
    |‖M (path x v u t)‖ - t * ‖M v‖| ≤ 2 * ‖M‖ * R * √t := by
  have ht' : 0 ≤ t := by linarith
  have hs : 1 ≤ √t := Real.le_sqrt_of_sq_le (by linarith)
  have hr := (norm_nonneg x).trans hx
  rw [show t * ‖M v‖ = ‖M (t • v)‖ by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht']]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← map_sub, show path x v u t - t • v = x + prim u t by unfold path; abel]
  refine (M.le_opNorm _).trans ?_
  calc
    _ ≤ ‖M‖ * (R + √t * R) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (norm_add_le _ _).trans (add_le_add hx ((norm_prim u ht').trans
        (mul_le_mul_of_nonneg_left hu (sqrt_nonneg _))))
    _ ≤ ‖M‖ * (R * √t + √t * R) := by gcongr; exact le_mul_of_one_le_right hr hs
    _ = _ := by ring

private lemma lower (hv : ∀ i, L i v ≠ 0) (hx : ‖x‖ ≤ R) (hu : ‖u‖ ≤ R) (t : ℝ) :
    reference L v t ≤ potential L (path x v u t) + ENNReal.ofReal R * majorant L v t := by
  have hr := (norm_nonneg x).trans hx
  unfold reference majorant potential
  split_ifs with ht
  · have ht' : 0 < t := by linarith
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hd := norm_pos_iff.mpr (hv i)
    have he := (abs_le.mp (deviation (v := v) (L i) hx hu ht)).2
    rw [← ofReal_norm, ← ENNReal.ofReal_mul hr, ← scale_eq ht' hd]
    apply reciprocal_lower (by positivity) (by positivity)
    linarith
  · exact bot_le

private lemma upper (hv : ∀ i, L i v ≠ 0) (hx : ‖x‖ ≤ R) (hu : ‖u‖ ≤ R) :
    ∀ᶠ t in atTop, potential L (path x v u t) ≤
      reference L v t + ENNReal.ofReal R * majorant L v t := by
  have hr := (norm_nonneg x).trans hx
  have hsmall : ∀ᶠ t : ℝ in atTop, ∀ i, 2 * (2 * ‖L i‖ * R * √t) ≤ t * ‖L i v‖ := by
    refine eventually_all.mpr fun i ↦ ?_
    have hd := norm_pos_iff.mpr (hv i)
    filter_upwards [eventually_ge_atTop ((4 * ‖L i‖ * R / ‖L i v‖) ^ 2)] with t ht
    have he := (div_le_iff₀ hd).mp (Real.le_sqrt_of_sq_le ht)
    have ht' := le_trans (sq_nonneg _) ht
    nlinarith [mul_le_mul_of_nonneg_right he (sqrt_nonneg t),
      congrArg (fun s ↦ s * ‖L i v‖) (sq_sqrt ht')]
  filter_upwards [hsmall, eventually_gt_atTop 1] with t hs ht
  have ht' : 0 < t := by linarith
  rw [reference, ite_eq_left ht, majorant, ite_eq_left ht, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hd := norm_pos_iff.mpr (hv i)
  have he := (abs_le.mp (deviation (v := v) (L i) hx hu ht)).1
  rw [← ofReal_norm, ← ENNReal.ofReal_mul hr, ← scale_eq ht' hd]
  exact reciprocal_upper (by positivity) (by positivity) (by linarith) (hs i)

private lemma excess_finite (hv : ∀ i, L i v ≠ 0)
    (hu : ∀ b : ℝ, ∫⁻ t in Ioc 0 b, potential L (path x v u t) < ∞) :
    ∫⁻ t in Ioi 0, potential L (path x v u t) - reference L v t < ∞ := by
  let r := max ‖x‖ ‖u‖
  obtain ⟨b, hb⟩ := eventually_atTop.1 ((upper L hv (le_max_left ‖x‖ ‖u‖) (le_max_right _ _)).and
    (eventually_ge_atTop 0))
  have hb' := (hb b le_rfl).2
  rw [← Ioc_union_Ioi_eq_Ioi hb', lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
  apply ENNReal.add_lt_top.mpr
  refine ⟨lt_of_le_of_lt (lintegral_mono fun _ ↦ tsub_le_self) (hu b), ?_⟩
  calc
    _ ≤ ∫⁻ t in Ioi b, ENNReal.ofReal r * majorant L v t := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact tsub_le_iff_left.mpr (hb t (le_of_lt ht)).1
    _ < ∞ := by
      rw [lintegral_const_mul _ (meas_majorant L v)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lt_of_le_of_lt (lintegral_mono_set (Ioi_subset_Ioi hb')) (majorant_finite L v))

private lemma choose_radius (a b c : ℝ≥0∞) (ha : a < ∞) (hb : b < ∞) (hc : c < ∞)
    (r : ℝ) : ∃ R > 0, r ≤ R ∧ a + (b + ENNReal.ofReal R * c) < ENNReal.ofReal (R ^ 2 / 2) := by
  let R := max r (2 * (a.toReal + b.toReal + c.toReal + 1))
  have he : 2 * (a.toReal + b.toReal + c.toReal + 1) ≤ R := le_max_right _ _
  have ha' := ENNReal.toReal_nonneg (a := a)
  have hb' := ENNReal.toReal_nonneg (a := b)
  have hc' := ENNReal.toReal_nonneg (a := c)
  have hr : 0 < R := by linarith
  refine ⟨R, hr, le_max_left _ _, ?_⟩
  have h : a.toReal + (b.toReal + R * c.toReal) < R ^ 2 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right he hr.le,
      mul_nonneg (show 0 ≤ R - 1 by linarith) (add_nonneg ha' hb')]
  have hh := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr h
  rwa [ENNReal.ofReal_add ha' (by positivity), ENNReal.ofReal_add hb' (by positivity),
    ENNReal.ofReal_mul hr.le, ENNReal.ofReal_toReal ha.ne, ENNReal.ofReal_toReal hb.ne,
    ENNReal.ofReal_toReal hc.ne] at hh

/-- For a finite family of continuous linear maps `L` between finite-dimensional real inner
product spaces with a `Shift L`, fix any `x` and any `v` with `L i v ≠ 0` for all `i`. There
exist `R > 0` and a measurable, everywhere finite, locally integrable `G` bounding the potential
along `path x v u` from below at all times for every `‖u‖ ≤ R`. There is a control in this ball
whose kinetic term plus the integral of the excess over `G` on the positive half-line is below
`R² / 2`. -/
public theorem exists_reference [FiniteDimensional ℝ E] (P : Shift L) (x v : F)
    (hv : ∀ i, L i v ≠ 0) :
    ∃ R > 0, ∃ G : ℝ → ℝ≥0∞, Measurable G ∧ (∀ t, G t ≠ ∞) ∧
      (∀ a b, ∫⁻ t in Ioc a b, G t < ∞) ∧
      (∀ u : Control F, ‖u‖ ≤ R → ∀ t, G t ≤ potential L (path x v u t)) ∧
      ∃ u : Control F, ‖u‖ ≤ R ∧ ENNReal.ofReal (‖u‖ ^ 2 / 2) +
        (∫⁻ t in Ioi 0, potential L (path x v u t) - G t) < ENNReal.ofReal (R ^ 2 / 2) := by
  obtain ⟨w, hw⟩ := exists_competitor L P x v
  obtain ⟨r, hr, hb, hcost⟩ := choose_radius _ _ _
    (ENNReal.ofReal_lt_top (r := ‖w‖ ^ 2 / 2)) (excess_finite L hv hw)
    (majorant_finite L v) (max ‖x‖ ‖w‖)
  let G (t : ℝ) := reference L v t - ENNReal.ofReal r * majorant L v t
  let M := ∑ i, ENNReal.ofReal (‖L i v‖)⁻¹
  have hm : M < ∞ := ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top
  have hG (t : ℝ) : G t ≤ M := tsub_le_self.trans (ref_le L v t)
  refine ⟨r, hr, G, (meas_reference L v).sub (measurable_const.mul (meas_majorant L v)),
    fun t ↦ (lt_of_le_of_lt (hG t) hm).ne, fun a b ↦ ?_, fun u hu t ↦ ?_,
    w, (le_max_right _ _).trans hb, lt_of_le_of_lt (add_le_add_right ?_ _) hcost⟩
  · refine lt_of_le_of_lt (lintegral_mono (g := fun _ ↦ M) hG) ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top hm measure_Ioc_lt_top
  · exact tsub_le_iff_right.mpr (lower L hv ((le_max_left _ _).trans hb) hu t)
  · rw [← lintegral_const_mul _ (meas_majorant L v),
      ← lintegral_add_right _ (g := fun t ↦ ENNReal.ofReal r * majorant L v t)
        (measurable_const.mul (meas_majorant L v))]
    exact lintegral_mono fun _ ↦ tsub_tsub_le_tsub_add

end HyperbolicMotions
