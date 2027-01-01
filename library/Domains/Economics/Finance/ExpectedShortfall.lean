/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Quantile
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Expected shortfall of finite losses

For a loss `X` on a finite sample space with probability weights `p` and a level
`0 < α < 1`, expected shortfall is defined by the Rockafellar-Uryasev convex formula
`expectedShortfall p α X = inf_c (c + E[(X - c)⁺] / (1 - α))` and by quantile integration
`quantileExpectedShortfall p α X = (1 - α)⁻¹ ∫_α^1 q_X(u) du`, where `q_X` is the lower
quantile (`ProbabilityTheory.cdfQuantile`) of the loss law. The infimum is attained at the
value-at-risk `q_X(α)`, the two definitions agree, and expected shortfall is subadditive. It is
not in general the naive conditional mean `E[X | X ≥ VaR]`: the two can differ when the loss
has an atom at the quantile, though an atom alone does not guarantee a difference.

## Main results

* `cdf_lossLaw_eq`: the cdf of the finite loss law.
* `expectedShortfall_eq_valueAtRisk_add`: the convex formula is minimized at value-at-risk.
* `quantileExpectedShortfall_eq_expectedShortfall`: the quantile-integral and convex
  definitions agree.
* `expectedShortfall_add_le`: subadditivity.

## References

* R. T. Rockafellar and S. Uryasev, *Optimization of conditional value-at-risk*, J. Risk 2
  (2000), 21–41.
* C. Acerbi and D. Tasche, *On the coherence of expected shortfall*, J. Banking Finance 26
  (2002), 1487–1503.
* H. Föllmer and T. Knispel, *Convex and coherent risk measures*, Encyclopedia of Quantitative
  Finance (2010), eq. (2.1).
-/

@[expose] public section

namespace MathlibExt.Probability.Finance.ExpectedShortfall

open Set

open MeasureTheory ProbabilityTheory

/-- The law `∑ ω, p ω • δ_{X ω}` of the loss `X` on a finite sample space with probability
weights `p`. It is defined for all real weights: each weight is clamped to `max (p ω) 0`, so a
negative weight puts no mass at its outcome. -/
noncomputable def lossLaw {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (X : Ω → ℝ) : Measure ℝ :=
  ∑ ω, ENNReal.ofReal (p ω) • Measure.dirac (X ω)

/-- Expected shortfall at level `α` of the loss `X` under the weights `p`, by the
Rockafellar-Uryasev formula `inf_c (c + E[(X - c)⁺] / (1 - α))`. For probability weights `p`
(nonnegative, summing to `1`) and `0 < α < 1` it is the expected shortfall of `X`, and the objective
is convex in `c`; it is evaluated for all real weights, with the raw weights. The infimum is taken
in the real numbers, so it is `0` when the values are not bounded below, as for `α = 1`, where the
convention `x / 0 = 0` reduces the objective to `c`. -/
noncomputable def expectedShortfall {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (α : ℝ)
    (X : Ω → ℝ) : ℝ :=
  ⨅ c : ℝ, (c + (∑ ω, p ω * max (X ω - c) 0) / (1 - α))

/-- Expected shortfall at level `α` by quantile integration: `(1 - α)⁻¹ ∫_α^1 q_X(u) du`, with `q_X`
the lower quantile of the loss law. It is the expected shortfall of a probability law for
probability weights `p` (nonnegative, summing to `1`). It is evaluated for all real weights, through
`lossLaw` (negative weights clamped to `0`), but for other weights the loss law need not be a
probability measure. With the convention `x / 0 = 0` it is `0` for `α = 1`. -/
noncomputable def quantileExpectedShortfall {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (α : ℝ)
    (X : Ω → ℝ) : ℝ :=
  (∫ u in α..1, cdfQuantile (lossLaw p X) u) / (1 - α)


/-- The loss law is a probability measure for nonnegative weights `p` summing to one. -/
theorem isProbabilityMeasure_lossLaw {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (X : Ω → ℝ) :
    IsProbabilityMeasure (lossLaw p X) := by
  refine ⟨?_⟩
  unfold lossLaw
  rw [sum_apply]
  have hdirac : ∀ a : ℝ, (Measure.dirac a) univ = 1 :=
    fun a => Measure.dirac_apply_of_mem (mem_univ a)
  simp only [smul_apply, hdirac, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i), hp1, ENNReal.ofReal_one]

/-- For nonnegative weights `p` summing to one, the cdf of the loss law at `x` is the total
weight of the outcomes with loss at most `x`. -/
theorem cdf_lossLaw_eq {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (X : Ω → ℝ) (x : ℝ) :
    cdf (lossLaw p X) x = ∑ ω ∈ Finset.univ.filter (fun ω => X ω ≤ x), p ω := by
  have : IsProbabilityMeasure (lossLaw p X) := isProbabilityMeasure_lossLaw hp hp1 X
  have h := ProbabilityTheory.ofReal_cdf (lossLaw p X) x
  have hsum : (lossLaw p X) (Iic x) =
      ∑ ω ∈ Finset.univ.filter (fun ω => X ω ≤ x), ENNReal.ofReal (p ω) := by
    unfold lossLaw
    rw [sum_apply, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro ω _
    rw [smul_apply]
    by_cases hx : X ω ≤ x
    · have hmem : X ω ∈ Iic x := hx
      simp [Measure.dirac_apply_of_mem hmem, hx]
    · have hmem : X ω ∉ Iic x := hx
      simp [Measure.dirac_apply' _ measurableSet_Iic, hx]
  rw [hsum] at h
  have h2 := congrArg ENNReal.toReal h
  simp only [ENNReal.toReal_ofReal (cdf_nonneg (lossLaw p X) x)] at h2
  rw [ENNReal.toReal_sum (fun a _ => ENNReal.ofReal_ne_top)] at h2
  rw [h2]
  apply Finset.sum_congr rfl
  intro ω _
  exact ENNReal.toReal_ofReal (hp ω)

/-- For a loss on a finite space with nonnegative weights summing to one and `0 < α < 1`,
the mass strictly below the lower `α`-quantile is at most `α`. -/
private theorem quantile_mass_lt {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (X : Ω → ℝ) :
    ∑ ω ∈ Finset.univ.filter (fun ω => X ω < cdfQuantile (lossLaw p X) α), p ω ≤ α := by
  rcases (Finset.univ.filter fun ω => X ω < cdfQuantile (lossLaw p X) α).eq_empty_or_nonempty
    with hS | hS
  · rw [hS, Finset.sum_empty]
    exact hα0.le
  · obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image _ X hS
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.univ.filter fun ω => X ω ≤ X v)
      (fun ω hω => by simpa using hmax ω hω) fun ω _ _ => hp ω).trans ?_
    rw [← cdf_lossLaw_eq hp hp1]
    apply le_of_lt
    rw [← not_le, ← cdfQuantile_le_iff _ ⟨hα0, hα1⟩]
    exact (Finset.mem_filter.mp hv).2.not_ge

/-- For a loss on a finite space with nonnegative weights summing to one and `0 < α < 1`,
the Rockafellar-Uryasev objective at the lower `α`-quantile is no greater than at any real `c`. -/
private theorem obj_ge_quantile {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (X : Ω → ℝ) (c : ℝ) :
    cdfQuantile (lossLaw p X) α +
        (∑ ω, p ω * max (X ω - cdfQuantile (lossLaw p X) α) 0) / (1 - α) ≤
      c + (∑ ω, p ω * max (X ω - c) 0) / (1 - α) := by
  set q := cdfQuantile (lossLaw p X) α
  -- The same bound works whether or not we count losses equal to q as below the cutoff.
  have slope (below : Ω → Prop) [dec : DecidablePred below]
      (hlt : ∀ ω, X ω < q → below ω) (hle : ∀ ω, below ω → X ω ≤ q) :
      (q - c) * (1 - ∑ ω ∈ Finset.univ.filter below, p ω) ≤
        ∑ ω, p ω * max (X ω - c) 0 - ∑ ω, p ω * max (X ω - q) 0 := by
    rw [← hp1, Finset.sum_filter, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun ω _ => ?_
    split_ifs with h
    · rw [max_eq_right (sub_nonpos.mpr (hle ω h)), sub_self, mul_zero, mul_zero, sub_zero]
      exact mul_nonneg (hp ω) (le_max_right _ _)
    · have hqX := le_of_not_gt (mt (hlt ω) h)
      rw [max_eq_left (sub_nonneg.mpr hqX), sub_zero]
      linarith [mul_le_mul_of_nonneg_left (le_max_left (X ω - c) 0) (hp ω)]
  have key : (q - c) * (1 - α) ≤
      ∑ ω, p ω * max (X ω - c) 0 - ∑ ω, p ω * max (X ω - q) 0 := by
    rcases le_total c q with hcq | hqc
    · refine le_trans ?_ (slope (fun ω => X ω < q) (fun _ h => h) (fun _ h => h.le))
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left (quantile_mass_lt hp hp1 hα0 hα1 X) 1)
        (sub_nonneg.mpr hcq)
    · refine le_trans ?_ (slope (fun ω => X ω ≤ q) (fun _ h => h.le) (fun _ h => h))
      rw [← cdf_lossLaw_eq hp hp1]
      exact mul_le_mul_of_nonpos_left (sub_le_sub_left (cdfQuantile_mem _ ⟨hα0, hα1⟩) 1)
        (sub_nonpos.mpr hqc)
  have hdiv := (le_div_iff₀ (sub_pos.mpr hα1)).mpr key
  rw [sub_div] at hdiv
  linarith

/-- For nonnegative weights `p` summing to one and `0 < α < 1`, the Rockafellar-Uryasev
infimum is attained at the value-at-risk `q_X(α)`, the lower `α`-quantile of the loss. -/
theorem expectedShortfall_eq_valueAtRisk_add {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (X : Ω → ℝ) :
    expectedShortfall p α X =
      cdfQuantile (lossLaw p X) α +
        (∑ ω, p ω * max (X ω - cdfQuantile (lossLaw p X) α) 0) / (1 - α) := by
  unfold expectedShortfall
  exact ciInf_eq_of_forall_ge_of_forall_gt_exists_lt
    (fun c => obj_ge_quantile hp hp1 hα0 hα1 X c)
    (fun _ ha' => ⟨cdfQuantile (lossLaw p X) α, ha'⟩)

/-- The quantile-integral and Rockafellar-Uryasev definitions of expected shortfall agree on
finite loss distributions (nonnegative weights `p` summing to one) at levels `0 < α < 1`. -/
theorem quantileExpectedShortfall_eq_expectedShortfall {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (X : Ω → ℝ) :
    quantileExpectedShortfall p α X = expectedShortfall p α X := by
  rw [expectedShortfall_eq_valueAtRisk_add hp hp1 hα0 hα1, quantileExpectedShortfall]
  set μ := lossLaw p X with hμ
  set t := cdfQuantile μ α
  have : IsProbabilityMeasure μ := isProbabilityMeasure_lossLaw hp hp1 X
  -- Inverse transform sampling gives both integrability and the integral of the excess loss.
  have hmap := map_cdfQuantile_restrict_Icc μ
  have hqm : AEMeasurable (cdfQuantile μ) (volume.restrict (Icc (0 : ℝ) 1)) :=
    (measurable_cdfQuantile μ).aemeasurable
  have hm : AEStronglyMeasurable (fun x : ℝ => max (x - t) 0)
      (Measure.map (cdfQuantile μ) (volume.restrict (Icc (0 : ℝ) 1))) :=
    ((measurable_id.sub_const t).max measurable_const).aestronglyMeasurable
  have hdirac (ω : Ω) : Integrable (fun x : ℝ => max (x - t) 0)
      (ENNReal.ofReal (p ω) • Measure.dirac (X ω)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hint : IntervalIntegrable (fun u => max (cdfQuantile μ u - t) 0) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    apply (integrable_map_measure hm hqm).mp
    rw [hmap, hμ, lossLaw]
    exact integrable_finsetSum_measure.mpr fun ω _ => hdirac ω
  have hsum : ∫ u in (0 : ℝ)..1, max (cdfQuantile μ u - t) 0 =
      ∑ ω, p ω * max (X ω - t) 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      ← integral_map hqm hm, hmap, hμ, lossLaw, integral_finsetSum_measure fun ω _ => hdirac ω]
    simp [integral_smul_measure, ENNReal.toReal_ofReal (hp _)]
  -- On (0, α] the excess vanishes; on (α, 1) it is the quantile minus t.
  have hα : α ∈ Ioo (0 : ℝ) 1 := ⟨hα0, hα1⟩
  have hα' : α ∈ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]
    exact Ioo_subset_Icc_self hα
  have hint0 := hint.mono_set (uIcc_subset_uIcc_left hα')
  have hint1 := hint.mono_set (uIcc_subset_uIcc_right hα')
  have hzero : ∫ u in (0 : ℝ)..α, max (cdfQuantile μ u - t) 0 = 0 := by
    refine intervalIntegral.integral_zero_ae (.of_forall fun u hu => ?_)
    rw [uIoc_of_le hα0.le] at hu
    exact max_eq_right (sub_nonpos.mpr (cdfQuantile_monoOn μ ⟨hu.1, hu.2.trans_lt hα1⟩ hα hu.2))
  have hq : ∫ u in α..1, cdfQuantile μ u =
      ∫ u in α..1, (t + max (cdfQuantile μ u - t) 0) := by
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le hα1.le]
    intro u hu
    have htu : t ≤ cdfQuantile μ u := cdfQuantile_monoOn μ hα ⟨hα0.trans hu.1, hu.2⟩ hu.1.le
    simp only [max_eq_left (sub_nonneg.mpr htu), add_sub_cancel]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint0 hint1, hzero, zero_add] at hsum
  rw [hq, intervalIntegral.integral_add intervalIntegrable_const hint1,
    intervalIntegral.integral_const, smul_eq_mul, hsum, add_div,
    mul_div_cancel_left₀ _ (sub_pos.mpr hα1).ne']

/-- **Subadditivity of expected shortfall** for losses on a finite probability space, at a
level `0 < α < 1`. -/
theorem expectedShortfall_add_le {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (X Y : Ω → ℝ) :
    expectedShortfall p α (X + Y) ≤ expectedShortfall p α X + expectedShortfall p α Y := by
  rw [expectedShortfall_eq_valueAtRisk_add hp hp1 hα0 hα1 (X + Y),
    expectedShortfall_eq_valueAtRisk_add hp hp1 hα0 hα1 X,
    expectedShortfall_eq_valueAtRisk_add hp hp1 hα0 hα1 Y]
  set qX := cdfQuantile (lossLaw p X) α
  set qY := cdfQuantile (lossLaw p Y) α
  refine (obj_ge_quantile hp hp1 hα0 hα1 (X + Y) (qX + qY)).trans ?_
  have hsum : ∑ ω, p ω * max ((X + Y) ω - (qX + qY)) 0 ≤
      ∑ ω, p ω * max (X ω - qX) 0 + ∑ ω, p ω * max (Y ω - qY) 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [← mul_add, Pi.add_apply, add_sub_add_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hp ω)
    simpa using max_add_add_le_max_add_max (a := X ω - qX) (b := Y ω - qY) (c := 0) (d := 0)
  rw [add_add_add_comm qX _ qY, ← add_div]
  exact add_le_add_right (div_le_div_of_nonneg_right hsum (sub_nonneg.mpr hα1.le)) _

end MathlibExt.Probability.Finance.ExpectedShortfall
