/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import MathlibExt.Combinatorics.MatrixDiscrepancy

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Smoothed Komlós discrepancy

The discrepancy of a column-admissible matrix after independent Gaussian perturbation is at most
`1 / d` with probability tending to one in the regime of the smoothed Komlós theorem.

The proof is promoted from an earlier FormalizedPapers formalization in
`FormalizedPapers.Combinatorics.BansalEtAl2022.SmoothedKomlos.Discrepancy` of Theorem 1.1 of
Bansal, Jiang, Meka, Singla and Sinha, *Smoothed analysis of the Komlós conjecture*
(arXiv:2204.11427v1). It applies a second-moment estimate to a weighted count of successful
signings. The Gram–Schmidt walk supplies the signing weights, and Gaussian interval estimates
control the pair probabilities.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace MatrixDiscrepancy

noncomputable section

private lemma measurableSet_discrepancy_add_le {d n : ℕ}
    (M : Matrix (Fin d) (Fin n) ℝ) (r : ENNReal) :
    MeasurableSet {R : Fin d → Fin n → ℝ | discrepancy (M + Matrix.of R) ≤ r} := by
  simp only [discrepancy_le_iff, Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro x
  refine measurableSet_le (ENNReal.continuous_ofReal.measurable.comp ?_) measurable_const
  change Measurable (fun R : Fin d → Fin n → ℝ =>
    ‖fun i : Fin d => ∑ j, (M i j + R i j) * signValue (x j)‖)
  fun_prop

private lemma secondMoment_failure_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (hX : MemLp X 2 μ) (hX_nonneg : ∀ ω, 0 ≤ X ω)
    (hmean : 0 < ∫ ω, X ω ∂μ) :
    μ {ω | ¬ 0 < X ω} ≤
      ENNReal.ofReal
        ((∫ ω, (X ω) ^ 2 ∂μ) / (∫ ω, X ω ∂μ) ^ 2 - 1) := by
  have hsub : {ω | ¬ 0 < X ω} ⊆
      {ω | (∫ ω, X ω ∂μ) ≤ |X ω - ∫ ω, X ω ∂μ|} := by
    intro ω hω
    have hzero : X ω = 0 := le_antisymm (le_of_not_gt hω) (hX_nonneg ω)
    simp [hzero, abs_of_pos hmean]
  have h := (measure_mono hsub).trans (meas_ge_le_variance_div_sq hX hmean)
  convert h using 1
  congr 1
  rw [variance_eq_sub hX, sub_div, div_self (ne_of_gt (sq_pos_of_pos hmean))]
  rfl

private lemma success_tendsto_one_of_failure_bound
    {Ω : ℕ → Type*} [∀ d, MeasurableSpace (Ω d)]
    (μ : (d : ℕ) → Measure (Ω d)) [∀ d, IsProbabilityMeasure (μ d)]
    (S : (d : ℕ) → Set (Ω d)) (hS : ∀ d, MeasurableSet (S d))
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hb : ∀ᶠ d in atTop, μ d (S d)ᶜ ≤ ENNReal.ofReal (e d)) :
    Tendsto (fun d => μ d (S d)) atTop (𝓝 1) := by
  have hfail : Tendsto (fun d => μ d (S d)ᶜ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds ?_ (Eventually.of_forall (fun _ => zero_le)) hb
    simpa using ENNReal.tendsto_ofReal he
  apply (ENNReal.tendsto_const_sub_nhds_zero_iff ENNReal.one_ne_top
    (fun _ => prob_le_one)).mp
  convert hfail using 1
  ext d
  rw [measure_compl (hS d) (measure_ne_top _ _), measure_univ]

private lemma growth_implies_eventually_positive_columns
    (σ : ℕ → ℝ) (hσ : ∀ d, 0 < σ d)
    (n : ℕ → ℕ)
    (hn : Tendsto
      (fun d : ℕ => (n d : ℝ) * (σ d) ^ (4 / 3 : ℝ) /
        ((d : ℝ) * Real.log (d : ℝ))) atTop atTop) :
    ∀ᶠ d in atTop, 0 < n d := by
  filter_upwards [hn.eventually_gt_atTop 0, eventually_gt_atTop (1 : ℕ)] with d hd hd1
  have hdl : 0 < (d : ℝ) * Real.log (d : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one hd1))
      (Real.log_pos (Nat.one_lt_cast.mpr hd1))
  have hprod : 0 < (n d : ℝ) * (σ d) ^ (4 / 3 : ℝ) :=
    (div_pos_iff_of_pos_right hdl).mp hd
  have hnp : 0 < (n d : ℝ) :=
    (mul_pos_iff_of_pos_right (Real.rpow_pos_of_pos (hσ d) _)).mp hprod
  exact Nat.cast_pos.mp hnp

private lemma growth_implies_columns_over_dimension
    (σ : ℕ → ℝ) (hσ : ∀ d, 0 < σ d) (hσ_le : ∀ d, σ d ≤ 1)
    (n : ℕ → ℕ)
    (hn : Tendsto
      (fun d : ℕ => (n d : ℝ) * (σ d) ^ (4 / 3 : ℝ) /
        ((d : ℝ) * Real.log (d : ℝ))) atTop atTop) :
    Tendsto (fun d : ℕ => (n d : ℝ) / (d : ℝ)) atTop atTop := by
  have hlog : Tendsto (fun d : ℕ => Real.log (d : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply tendsto_atTop_mono' atTop ?_ hn
  filter_upwards [hlog.eventually_ge_atTop 1, eventually_gt_atTop (1 : ℕ)] with d hld hd
  have hd0 : 0 < (d : ℝ) := Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one hd)
  have hσpow : (σ d) ^ (4 / 3 : ℝ) ≤ 1 :=
    Real.rpow_le_one (hσ d).le (hσ_le d) (by positivity)
  calc
    (n d : ℝ) * (σ d) ^ (4 / 3 : ℝ) / ((d : ℝ) * Real.log (d : ℝ)) ≤
        (n d : ℝ) / ((d : ℝ) * Real.log (d : ℝ)) := by
      apply div_le_div_of_nonneg_right _ (mul_nonneg hd0.le (zero_le_one.trans hld))
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) hσpow
    _ ≤ (n d : ℝ) / (d : ℝ) := by
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) hd0
      exact le_mul_of_one_le_right hd0.le hld

private lemma exponential_tail_moment_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℝ) (hZ : AEMeasurable Z μ)
    (K L B : ℝ) (hK : 0 < K) (hKL : K < L) (hB : 0 ≤ B)
    (htail : ∀ t : ℝ, B < t → μ {ω | t ≤ Z ω} ≤ ENNReal.ofReal (Real.exp (-t / K))) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (Z ω / L)) ∂μ) ≤
      ENNReal.ofReal (Real.exp (B / L) + 1 / (L / K - 1)) := by
  have hL : 0 < L := hK.trans hKL
  have hp : -(L / K) < -1 := neg_lt_neg ((lt_div_iff₀ hK).mpr (by simpa using hKL))
  have hs0 : 1 ≤ Real.exp (B / L) := Real.one_le_exp_iff.mpr (div_nonneg hB hL.le)
  have hZexp : AEMeasurable (fun ω => Real.exp (Z ω / L)) μ := (hZ.div_const L).exp
  rw [lintegral_eq_lintegral_meas_lt μ
    (ae_of_all μ (fun ω => (Real.exp_pos (Z ω / L)).le)) hZexp]
  have hpoint : ∀ s : ℝ, 0 < s →
      μ {ω | s < Real.exp (Z ω / L)} ≤
        (Set.Ioc (0 : ℝ) (Real.exp (B / L))).indicator (fun _ => (1 : ENNReal)) s +
        (Set.Ioi (1 : ℝ)).indicator
          (fun s => ENNReal.ofReal (s ^ (-(L / K)))) s := by
    intro s hs
    by_cases hsb : s ≤ Real.exp (B / L)
    · have hmem : s ∈ Set.Ioc (0 : ℝ) (Real.exp (B / L)) := ⟨hs, hsb⟩
      rw [Set.indicator_of_mem hmem]
      exact prob_le_one.trans (le_add_right le_rfl)
    · have hsb' : Real.exp (B / L) < s := lt_of_not_ge hsb
      have hs1 : 1 < s := hs0.trans_lt hsb'
      have hBt : B < L * Real.log s := by
        have hh : B / L < Real.log s := (Real.lt_log_iff_exp_lt hs).mpr hsb'
        exact (div_lt_iff₀ hL).mp hh |>.trans_eq (mul_comm _ _)
      have hsub : {ω | s < Real.exp (Z ω / L)} ⊆ {ω | L * Real.log s ≤ Z ω} := by
        intro ω hω
        have hh : Real.log s < Z ω / L := (Real.log_lt_iff_lt_exp hs).mpr hω
        exact ((lt_div_iff₀ hL).mp hh).le.trans_eq' (mul_comm _ _)
      have hprob := (measure_mono hsub).trans (htail (L * Real.log s) hBt)
      have hrpow : Real.exp (-(L * Real.log s) / K) = s ^ (-(L / K)) := by
        rw [Real.rpow_def_of_pos hs]
        congr 1
        ring
      rw [hrpow] at hprob
      rw [Set.indicator_of_notMem (show s ∉ Set.Ioc (0 : ℝ) (Real.exp (B / L))
        from fun h => hsb h.2),
        Set.indicator_of_mem (show s ∈ Set.Ioi (1 : ℝ) from hs1), zero_add]
      exact hprob
  apply le_trans (b := ∫⁻ s in Set.Ioi (0 : ℝ),
    (Set.Ioc (0 : ℝ) (Real.exp (B / L))).indicator (fun _ => (1 : ENNReal)) s +
    (Set.Ioi (1 : ℝ)).indicator (fun s => ENNReal.ofReal (s ^ (-(L / K)))) s)
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact hpoint s hs
  · rw [lintegral_add_left]
    · have hfirst :
          (∫⁻ s in Set.Ioi (0 : ℝ),
            (Set.Ioc (0 : ℝ) (Real.exp (B / L))).indicator (fun _ => (1 : ENNReal)) s) =
            ENNReal.ofReal (Real.exp (B / L)) := by
        rw [lintegral_indicator measurableSet_Ioc, lintegral_one, Measure.restrict_apply_univ,
          Measure.restrict_apply measurableSet_Ioc,
          Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self, Real.volume_Ioc, sub_zero]
      have hsecond :
          (∫⁻ s in Set.Ioi (0 : ℝ),
            (Set.Ioi (1 : ℝ)).indicator
              (fun s => ENNReal.ofReal (s ^ (-(L / K)))) s) =
            ENNReal.ofReal (1 / (L / K - 1)) := by
        rw [lintegral_indicator measurableSet_Ioi,
          Measure.restrict_restrict measurableSet_Ioi,
          Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi (by exact zero_le_one))]
        rw [← ofReal_integral_eq_lintegral_ofReal
          (integrableOn_Ioi_rpow_of_lt hp zero_lt_one)]
        · rw [integral_Ioi_rpow_of_lt hp zero_lt_one, Real.one_rpow]
          congr 1
          rw [show -(L / K) + 1 = -(L / K - 1) by ring,
            div_neg, neg_div, neg_neg]
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
          exact Real.rpow_nonneg (zero_le_one.trans hs.le) _
      have hi : 0 ≤ 1 / (L / K - 1) :=
        div_nonneg zero_le_one (sub_nonneg.mpr (le_of_lt (neg_lt_neg_iff.mp hp)))
      rw [hfirst, hsecond, ← ENNReal.ofReal_add (Real.exp_pos _).le hi]
    · exact measurable_const.indicator measurableSet_Ioc

/-! ## Centered Bernoulli estimates for the Gram–Schmidt walk -/

private noncomputable def bernoulliExp (x s : ℝ) : ℝ := Real.cosh s + x * Real.sinh s

private noncomputable def centeredLogBernoulli (x s : ℝ) : ℝ :=
  Real.log (bernoulliExp x s) - x * s

private noncomputable def centeredLogBernoulliDeriv (x s : ℝ) : ℝ :=
  (Real.sinh s + x * Real.cosh s) / bernoulliExp x s - x

private lemma bernoulliExp_pos {x : ℝ} (hx : |x| ≤ 1) (s : ℝ) : 0 < bernoulliExp x s := by
  rw [abs_le] at hx
  have he : 0 < Real.exp s := Real.exp_pos s
  have he' : 0 < Real.exp (-s) := Real.exp_pos (-s)
  have hrepr : bernoulliExp x s =
      ((1 + x) * Real.exp s + (1 - x) * Real.exp (-s)) / 2 := by
    unfold bernoulliExp
    rw [Real.cosh_eq, Real.sinh_eq]
    ring
  rw [hrepr]
  apply div_pos _ (by positivity)
  by_cases hh : x = -1
  · rw [hh]
    simpa using mul_pos (show (0 : ℝ) < 2 by positivity) he'
  · have hxp : 0 < 1 + x := by
      have hlt : -1 < x := lt_of_le_of_ne hx.1 (Ne.symm hh)
      linarith
    exact add_pos_of_pos_of_nonneg (mul_pos hxp he) (mul_nonneg (by linarith) he'.le)

private lemma hasDerivAt_bernoulliExp (x s : ℝ) :
    HasDerivAt (bernoulliExp x) (Real.sinh s + x * Real.cosh s) s := by
  exact (Real.hasDerivAt_cosh s).add ((Real.hasDerivAt_sinh s).const_mul x)

private lemma hasDerivAt_centeredLogBernoulli {x : ℝ} (hx : |x| ≤ 1) (s : ℝ) :
    HasDerivAt (centeredLogBernoulli x) (centeredLogBernoulliDeriv x s) s := by
  have h := ((hasDerivAt_bernoulliExp x s).log (bernoulliExp_pos hx s).ne').sub
    ((hasDerivAt_id s).const_mul x)
  change HasDerivAt (centeredLogBernoulli x)
    ((Real.sinh s + x * Real.cosh s) / bernoulliExp x s - x * 1) s at h
  simpa only [mul_one, centeredLogBernoulliDeriv] using h

private lemma bernoulliExp_sq_identity (x s : ℝ) :
    (bernoulliExp x s) ^ 2 - (Real.sinh s + x * Real.cosh s) ^ 2 = 1 - x ^ 2 := by
  have h := Real.cosh_sq_sub_sinh_sq s
  unfold bernoulliExp
  calc
    (Real.cosh s + x * Real.sinh s) ^ 2 -
        (Real.sinh s + x * Real.cosh s) ^ 2 =
        (1 - x ^ 2) * (Real.cosh s ^ 2 - Real.sinh s ^ 2) := by ring
    _ = 1 - x ^ 2 := by rw [h, mul_one]

private lemma hasDerivAt_centeredLogBernoulliDeriv {x : ℝ} (hx : |x| ≤ 1) (s : ℝ) :
    HasDerivAt (centeredLogBernoulliDeriv x)
      ((1 - x ^ 2) / (bernoulliExp x s) ^ 2) s := by
  have hb := hasDerivAt_bernoulliExp x s
  have ha := (Real.hasDerivAt_sinh s).add ((Real.hasDerivAt_cosh s).const_mul x)
  have hh := (ha.div hb (bernoulliExp_pos hx s).ne').sub_const x
  convert hh using 1
  · unfold centeredLogBernoulliDeriv bernoulliExp
    rfl
  · rw [← bernoulliExp_sq_identity x s]
    congr 1
    unfold bernoulliExp
    simp only [Pi.add_apply]
    ring

private lemma centeredLogBernoulliDeriv_rate {x : ℝ} (hx : |x| ≤ 1) (s : ℝ) :
    0 ≤ (1 - x ^ 2) / (bernoulliExp x s) ^ 2 ∧
      (1 - x ^ 2) / (bernoulliExp x s) ^ 2 ≤ 1 := by
  have hb : 0 < (bernoulliExp x s) ^ 2 := sq_pos_of_pos (bernoulliExp_pos hx s)
  have hx2 : x ^ 2 ≤ 1 := by
    have := sq_le_sq₀ (abs_nonneg x) zero_le_one |>.mpr hx
    simpa using this
  constructor
  · exact div_nonneg (sub_nonneg.mpr hx2) hb.le
  · rw [div_le_one hb]
    have hh := bernoulliExp_sq_identity x s
    linarith [sq_nonneg (Real.sinh s + x * Real.cosh s)]

private lemma centeredLogBernoulliDeriv_monotone {x : ℝ} (hx : |x| ≤ 1) :
    Monotone (centeredLogBernoulliDeriv x) :=
  monotone_of_hasDerivAt_nonneg (hasDerivAt_centeredLogBernoulliDeriv hx)
    (fun s => (centeredLogBernoulliDeriv_rate hx s).1)

private lemma centeredLogBernoulliDeriv_abs_le {x : ℝ} (hx : |x| ≤ 1) (s : ℝ) :
    |centeredLogBernoulliDeriv x s| ≤ |s| := by
  have hbound : ∀ t : ℝ, ‖deriv (centeredLogBernoulliDeriv x) t‖ ≤ (1 : ℝ) := by
    intro t
    rw [(hasDerivAt_centeredLogBernoulliDeriv hx t).deriv, Real.norm_eq_abs,
      abs_of_nonneg (centeredLogBernoulliDeriv_rate hx t).1]
    exact (centeredLogBernoulliDeriv_rate hx t).2
  have hh := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hasDerivAt_centeredLogBernoulliDeriv hx t).differentiableAt)
    (fun t _ => hbound t) (Set.mem_univ 0) (Set.mem_univ s)
  simpa [centeredLogBernoulliDeriv, bernoulliExp] using hh

private lemma centeredLogBernoulliDeriv_zero (x : ℝ) : centeredLogBernoulliDeriv x 0 = 0 := by
  simp [centeredLogBernoulliDeriv, bernoulliExp]

private lemma centeredLogBernoulli_zero (x : ℝ) : centeredLogBernoulli x 0 = 0 := by
  simp [centeredLogBernoulli, bernoulliExp]

private lemma centeredLogBernoulliDeriv_bounds {x : ℝ} (hx : |x| ≤ 1) (s : ℝ) :
    (0 ≤ s → 0 ≤ centeredLogBernoulliDeriv x s ∧ centeredLogBernoulliDeriv x s ≤ s) ∧
    (s ≤ 0 → s ≤ centeredLogBernoulliDeriv x s ∧ centeredLogBernoulliDeriv x s ≤ 0) := by
  have ha := centeredLogBernoulliDeriv_abs_le hx s
  have hm := centeredLogBernoulliDeriv_monotone hx
  constructor
  · intro hs
    have h0 : 0 ≤ centeredLogBernoulliDeriv x s := by
      simpa only [centeredLogBernoulliDeriv_zero] using hm hs
    exact ⟨h0, by simpa only [abs_of_nonneg h0, abs_of_nonneg hs] using ha⟩
  · intro hs
    have h0 : centeredLogBernoulliDeriv x s ≤ 0 := by
      simpa only [centeredLogBernoulliDeriv_zero] using hm hs
    exact ⟨by simpa only [abs_of_nonpos h0, abs_of_nonpos hs, neg_le_neg_iff] using ha, h0⟩

private lemma centeredLogBernoulli_le_sq {x : ℝ} (hx : |x| ≤ 1) (s : ℝ) :
    centeredLogBernoulli x s ≤ s ^ 2 := by
  have hd (t : ℝ) : HasDerivAt
      (fun t => centeredLogBernoulli x t - t ^ 2)
      (centeredLogBernoulliDeriv x t - 2 * t) t := by
    convert (hasDerivAt_centeredLogBernoulli hx t).sub ((hasDerivAt_id t).pow 2) using 1
    · rfl
    · simp
  by_cases hs : 0 ≤ s
  · have hm : AntitoneOn (fun t => centeredLogBernoulli x t - t ^ 2) (Set.Ici 0) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (fun t _ => (hd t).continuousAt.continuousWithinAt)
        (fun t _ => (hd t).hasDerivWithinAt)
      intro t ht
      have ht0 : 0 ≤ t := le_of_lt (show 0 < t by simpa using ht)
      have hh := (centeredLogBernoulliDeriv_bounds hx t).1 ht0
      linarith
    have hh := hm (show (0 : ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr hs) hs
    simpa only [centeredLogBernoulli_zero, zero_pow (show 2 ≠ 0 from by simp),
      sub_zero, sub_nonpos] using hh
  · have hs0 : s ≤ 0 := le_of_not_ge hs
    have hm : MonotoneOn (fun t => centeredLogBernoulli x t - t ^ 2) (Set.Iic 0) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic 0)
        (fun t _ => (hd t).continuousAt.continuousWithinAt)
        (fun t _ => (hd t).hasDerivWithinAt)
      intro t ht
      have ht0 : t ≤ 0 := le_of_lt (show t < 0 by simpa using ht)
      have hh := (centeredLogBernoulliDeriv_bounds hx t).2 ht0
      linarith
    have hh := hm (Set.mem_Iic.mpr hs0)
      (show (0 : ℝ) ∈ Set.Iic 0 from Set.mem_Iic.mpr le_rfl) hs0
    simpa only [centeredLogBernoulli_zero, zero_pow (show 2 ≠ 0 from by simp),
      sub_zero, sub_nonpos] using hh

private lemma centeredLogBernoulli_loss {x : ℝ} (hx : |x| ≤ 1) (s t : ℝ) :
    centeredLogBernoulli x t - centeredLogBernoulli x s ≤
      |t - s| * (|s| + |t|) := by
  have hsI : s ∈ Set.uIcc s t := Set.left_mem_uIcc
  have htI : t ∈ Set.uIcc s t := Set.right_mem_uIcc
  have hbound : ∀ z ∈ Set.uIcc s t, |centeredLogBernoulliDeriv x z| ≤ |s| + |t| := by
    intro z hz
    have hz0 : |z| ≤ max |s| |t| := by
      have hsz : -(max |s| |t|) ≤ z := by
        have ha : -(max |s| |t|) ≤ s :=
          (neg_le_neg (le_max_left _ _)).trans (neg_abs_le s)
        have hb : -(max |s| |t|) ≤ t :=
          (neg_le_neg (le_max_right _ _)).trans (neg_abs_le t)
        exact (le_min ha hb).trans hz.1
      have htz : z ≤ max |s| |t| := by
        exact hz.2.trans (max_le
          ((le_abs_self s).trans (le_max_left _ _))
          ((le_abs_self t).trans (le_max_right _ _)))
      exact abs_le.mpr ⟨hsz, htz⟩
    exact (centeredLogBernoulliDeriv_abs_le hx z).trans
      (hz0.trans (max_le (le_add_of_nonneg_right (abs_nonneg t))
        (le_add_of_nonneg_left (abs_nonneg s))))
  have hh := (convex_uIcc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hasDerivAt_centeredLogBernoulli hx z).hasDerivWithinAt)
    (fun z hz => by simpa only [Real.norm_eq_abs] using hbound z hz) hsI htI
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, mul_comm] using hh)

private lemma centeredLogBernoulli_interpolation {x δ q p : ℝ}
    (hx : |x| ≤ 1) (hxp : |x + δ| ≤ 1) :
    Real.exp (δ * q + centeredLogBernoulli (x + δ) p - centeredLogBernoulli x q) ≤
      (1 + δ * (Real.sinh q / bernoulliExp x q)) *
        Real.exp (|p - q| * (|q| + |p|)) := by
  have hpq := centeredLogBernoulli_loss hxp q p
  have hid :
      Real.exp (δ * q + centeredLogBernoulli (x + δ) q - centeredLogBernoulli x q) =
        1 + δ * (Real.sinh q / bernoulliExp x q) := by
    have heq : δ * q + centeredLogBernoulli (x + δ) q - centeredLogBernoulli x q =
        Real.log (bernoulliExp (x + δ) q) - Real.log (bernoulliExp x q) := by
      unfold centeredLogBernoulli
      ring
    rw [heq, Real.exp_sub, Real.exp_log (bernoulliExp_pos hxp q),
      Real.exp_log (bernoulliExp_pos hx q)]
    rw [show bernoulliExp (x + δ) q = bernoulliExp x q + δ * Real.sinh q by
      unfold bernoulliExp
      ring]
    rw [add_div, div_self (bernoulliExp_pos hx q).ne', mul_div_assoc]
  calc
    Real.exp (δ * q + centeredLogBernoulli (x + δ) p - centeredLogBernoulli x q) =
        Real.exp (δ * q + centeredLogBernoulli (x + δ) q - centeredLogBernoulli x q) *
          Real.exp (centeredLogBernoulli (x + δ) p - centeredLogBernoulli (x + δ) q) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (δ * q + centeredLogBernoulli (x + δ) q - centeredLogBernoulli x q) *
        Real.exp (|p - q| * (|q| + |p|)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hpq) (Real.exp_pos _).le
    _ = _ := by rw [hid]

private lemma centeredLogBernoulli_at_sign {x : ℝ} (hx : x = 1 ∨ x = -1) (s : ℝ) :
    centeredLogBernoulli x s = 0 := by
  rcases hx with rfl | rfl
  · have he : bernoulliExp 1 s = Real.exp s := by
      unfold bernoulliExp
      rw [Real.cosh_eq, Real.sinh_eq]
      ring
    rw [centeredLogBernoulli, he, Real.log_exp, one_mul, sub_self]
  · have he : bernoulliExp (-1) s = Real.exp (-s) := by
      unfold bernoulliExp
      rw [Real.cosh_eq, Real.sinh_eq]
      ring
    rw [centeredLogBernoulli, he, Real.log_exp, neg_one_mul, sub_self]

/-! ## Gram–Schmidt walk and subgaussian signing weights -/

private noncomputable def vectorSpan {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ι : Type*} (v : ι → E) (A : Finset ι) : Submodule ℝ E :=
  Submodule.span ℝ (v '' (A : Set ι))

private lemma vectorSpan_mono {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ι : Type*} (v : ι → E) {A B : Finset ι} (hAB : A ⊆ B) :
    vectorSpan v A ≤ vectorSpan v B :=
  Submodule.span_mono (Set.image_mono hAB)

private lemma vector_mem_vectorSpan {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ι : Type*} (v : ι → E) {A : Finset ι} {i : ι} (hi : i ∈ A) :
    v i ∈ vectorSpan v A :=
  Submodule.subset_span (Set.mem_image_of_mem v hi)

private noncomputable def pivotResidual {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [DecidableEq ι]
    (v : ι → E) (A : Finset ι) (p : ι) : E :=
  v p - (vectorSpan v (A.erase p)).starProjection (v p)

private lemma nested_projection_difference_mem_orthogonal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U V : Submodule ℝ E) (hVU : V ≤ U) (v : E) :
    U.starProjection v - V.starProjection v ∈ Vᗮ := by
  have he : U.starProjection v - V.starProjection v =
      (v - V.starProjection v) - (v - U.starProjection v) := by abel
  rw [he]
  exact Vᗮ.sub_mem (V.sub_starProjection_mem_orthogonal v)
    (Submodule.orthogonal_le hVU (U.sub_starProjection_mem_orthogonal v))

private lemma nested_projection_norm_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U V : Submodule ℝ E) (hVU : V ≤ U) (v : E) :
    ‖U.starProjection v‖ ^ 2 =
      ‖V.starProjection v‖ ^ 2 + ‖U.starProjection v - V.starProjection v‖ ^ 2 := by
  have hh := norm_add_sq_real (V.starProjection v) (U.starProjection v - V.starProjection v)
  have ho : inner ℝ (V.starProjection v) (U.starProjection v - V.starProjection v) = 0 :=
    V.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem _ _)
      (nested_projection_difference_mem_orthogonal U V hVU v)
  simpa only [add_sub_cancel, ho, mul_zero, add_zero] using hh

private lemma pivot_direction_exists {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → E) (A : Finset ι) {p : ι} (hp : p ∈ A) :
    ∃ u : ι → ℝ, u p = 1 ∧ (∀ i, i ∉ A → u i = 0) ∧
      ∑ i, u i • v i = pivotResidual v A p := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).mp
    ((vectorSpan v (A.erase p)).starProjection_apply_mem (v p))
  let u : ι → ℝ := fun i => if i = p then 1 else if i ∈ A then -c i else 0
  refine ⟨u, by simp [u], ?_, ?_⟩
  · intro i hi
    have hip : i ≠ p := fun h => hi (h.symm ▸ hp)
    simp [u, hip, hi]
  · have huA : ∑ i, u i • v i = ∑ i ∈ A, u i • v i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ A)
      intro i hi hiA
      have hip : i ≠ p := fun h => hiA (h.symm ▸ hp)
      simp [u, hip, hiA]
    rw [huA, ← Finset.add_sum_erase A (fun i => u i • v i) hp]
    simp only [u, ite_true, one_smul]
    have herase : ∑ i ∈ A.erase p, (if i = p then (1 : ℝ) else if i ∈ A then -c i else 0) • v i =
        -(∑ i ∈ A.erase p, c i • v i) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_erase.mp hi
      simp only [hi'.1, hi'.2, ite_false, ite_true, neg_smul]
    rw [herase, hc]
    exact (sub_eq_add_neg _ _).symm

private lemma bernoulli_mixture_identity {x δp δm a b q : ℝ}
    (ha : a + b = 1) (hδ : a * δp + b * δm = 0) :
    a * (1 + δp * (Real.sinh q / bernoulliExp x q)) +
      b * (1 + δm * (Real.sinh q / bernoulliExp x q)) = 1 := by
  calc
    _ = (a + b) + (a * δp + b * δm) * (Real.sinh q / bernoulliExp x q) := by ring
    _ = 1 := by rw [ha, hδ, zero_mul, add_zero]

private lemma positive_cube_step {ι : Type*} [Finite ι]
    (x u : ι → ℝ) (hx : ∀ i, |x i| ≤ 1)
    (hu : ∀ i, u i ≠ 0 → |x i| < 1) (hu0 : ∃ i, u i ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ i, |x i + δ * u i| ≤ 1) ∧
      ∃ i, |x i| < 1 ∧ |x i + δ * u i| = 1 := by
  cases nonempty_fintype ι
  classical
  let A : Finset ι := Finset.univ.filter (fun i => u i ≠ 0)
  let bound : ι → ℝ := fun i => if 0 < u i then (1 - x i) / u i else (-1 - x i) / u i
  have hA : A.Nonempty := by
    obtain ⟨i, hi⟩ := hu0
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hbpos : ∀ i ∈ A, 0 < bound i := by
    intro i hi
    have hui : u i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hxi := abs_lt.mp (hu i hui)
    dsimp [bound]
    split_ifs with hpos
    · exact div_pos (by linarith) hpos
    · exact div_pos_of_neg_of_neg (by linarith) (lt_of_le_of_ne (le_of_not_gt hpos) hui)
  obtain ⟨k, hk, hmin⟩ := A.exists_min_image bound hA
  refine ⟨bound k, hbpos k hk, ?_, k, hu k (Finset.mem_filter.mp hk).2, ?_⟩
  · intro i
    by_cases hui : u i = 0
    · simpa only [hui, mul_zero, add_zero] using hx i
    have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hui⟩
    have hki := hmin i hiA
    have hxil := abs_le.mp (hx i)
    rw [abs_le]
    by_cases hi : 0 < u i
    · have hstep : bound k * u i ≤ 1 - x i := by
        apply (le_div_iff₀ hi).mp
        simpa only [bound, ite_eq_left hi] using hki
      have hstep0 : 0 ≤ bound k * u i := mul_nonneg (hbpos k hk).le hi.le
      constructor <;> linarith
    · have hi' : u i < 0 := lt_of_le_of_ne (le_of_not_gt hi) hui
      have hstep : -1 - x i ≤ bound k * u i := by
        apply (le_div_iff_of_neg hi').mp
        simpa only [bound, ite_eq_right hi] using hki
      have hstep0 : bound k * u i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hbpos k hk).le hi'.le
      constructor <;> linarith
  · have huk : u k ≠ 0 := (Finset.mem_filter.mp hk).2
    dsimp [bound]
    split_ifs with hkpos
    · rw [div_mul_cancel₀ _ huk]
      have he : x k + (1 - x k) = 1 := by ring
      rw [he, abs_one]
    · rw [div_mul_cancel₀ _ huk]
      have he : x k + (-1 - x k) = -1 := by ring
      rw [he, abs_neg, abs_one]

private lemma two_cube_steps {ι : Type*} [Finite ι]
    (x u : ι → ℝ) (hx : ∀ i, |x i| ≤ 1)
    (hu : ∀ i, u i ≠ 0 → |x i| < 1) (hu0 : ∃ i, u i ≠ 0) :
    ∃ δp δm a b : ℝ,
      0 < δp ∧ δm < 0 ∧ 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ a * δp + b * δm = 0 ∧
      (∀ i, |x i + δp * u i| ≤ 1) ∧
      (∀ i, |x i + δm * u i| ≤ 1) ∧
      (∃ i, |x i| < 1 ∧ |x i + δp * u i| = 1) ∧
      (∃ i, |x i| < 1 ∧ |x i + δm * u i| = 1) := by
  cases nonempty_fintype ι
  obtain ⟨δp, hδp, hxp, hip⟩ := positive_cube_step x u hx hu hu0
  have hneg : ∀ i, -u i ≠ 0 → |x i| < 1 := fun i h => hu i (neg_ne_zero.mp h)
  have hneg0 : ∃ i, -u i ≠ 0 := by
    obtain ⟨i, hi⟩ := hu0
    exact ⟨i, neg_ne_zero.mpr hi⟩
  obtain ⟨δn, hδn, hxn, hin⟩ := positive_cube_step x (fun i => -u i) hx hneg hneg0
  have hsum : 0 < δp + δn := add_pos hδp hδn
  refine ⟨δp, -δn, δn / (δp + δn), δp / (δp + δn), hδp,
    neg_lt_zero.mpr hδn, div_nonneg hδn.le hsum.le,
    div_nonneg hδp.le hsum.le, ?_, ?_, hxp, ?_, hip, ?_⟩
  · rw [← add_div, add_comm δn δp, div_self hsum.ne']
  · ring
  · intro i
    simpa only [neg_mul, mul_neg] using hxn i
  · simpa only [neg_mul, mul_neg] using hin

private noncomputable def fractionalCoordinates {ι : Type*} [Fintype ι] (x : ι → ℝ) : Finset ι :=
  Finset.univ.filter (fun i => |x i| < 1)

private lemma mem_fractionalCoordinates {ι : Type*} [Fintype ι] (x : ι → ℝ) (i : ι) :
    i ∈ fractionalCoordinates x ↔ |x i| < 1 := by
  classical
  simp only [fractionalCoordinates, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma fractionalCoordinates_step_subset {ι : Type*} [Fintype ι]
    (x u : ι → ℝ) (δ : ℝ) (hu : ∀ i, i ∉ fractionalCoordinates x → u i = 0) :
    fractionalCoordinates (fun i => x i + δ * u i) ⊆ fractionalCoordinates x := by
  intro i hi
  by_contra hni
  have hzero := hu i hni
  rw [mem_fractionalCoordinates, hzero, mul_zero, add_zero] at hi
  exact hni ((mem_fractionalCoordinates x i).mpr hi)

private lemma fractionalCoordinates_step_card_lt {ι : Type*} [Fintype ι]
    (x u : ι → ℝ) (δ : ℝ) (hu : ∀ i, i ∉ fractionalCoordinates x → u i = 0)
    (hi : ∃ i, |x i| < 1 ∧ |x i + δ * u i| = 1) :
    (fractionalCoordinates (fun i => x i + δ * u i)).card < (fractionalCoordinates x).card := by
  obtain ⟨i, hxi, hyi⟩ := hi
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_subset_ne).mpr ⟨fractionalCoordinates_step_subset x u δ hu, ?_⟩
  intro he
  have hi' : i ∈ fractionalCoordinates (fun i => x i + δ * u i) :=
    he ▸ (mem_fractionalCoordinates x i).mpr hxi
  have hlt := (mem_fractionalCoordinates _ i).mp hi'
  exact (lt_irrefl (1 : ℝ)) (hyi ▸ hlt)

private lemma fixed_coordinate_is_sign {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (hx : ∀ i, |x i| ≤ 1) {i : ι} (hi : i ∉ fractionalCoordinates x) :
    x i = 1 ∨ x i = -1 := by
  have he : |x i| = 1 := le_antisymm (hx i)
    (le_of_not_gt (fun h => hi ((mem_fractionalCoordinates x i).mpr h)))
  exact (abs_eq (show (0 : ℝ) ≤ 1 from zero_le_one)).mp he

private lemma linear_discrepancy_step {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ι : Type*} [Fintype ι] (v : ι → E) (x u : ι → ℝ) (δ : ℝ) :
    (∑ i, (x i + δ * u i) • v i) = (∑ i, x i • v i) + δ • ∑ i, u i • v i := by
  simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

private lemma projection_inner_of_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U : Submodule ℝ E) (θ z : E) (hz : z ∈ U) :
    inner ℝ θ z = inner ℝ (U.starProjection θ) z := by
  rw [U.inner_starProjection_left_eq_right,
    (Submodule.starProjection_eq_self_iff (K := U)).mpr hz]

private lemma projection_difference_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U V : Submodule ℝ E) (θ z : E)
    (hzU : z ∈ U) (hzV : z ∈ Vᗮ) :
    inner ℝ θ z = inner ℝ (U.starProjection θ - V.starProjection θ) z := by
  rw [inner_sub_left,
    V.inner_right_of_mem_orthogonal (V.starProjection_apply_mem θ) hzV, sub_zero]
  exact projection_inner_of_mem U θ z hzU

private lemma projection_difference_cauchy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U V : Submodule ℝ E) (θ z : E)
    (hzU : z ∈ U) (hzV : z ∈ Vᗮ) :
    |inner ℝ θ z| ≤ ‖U.starProjection θ - V.starProjection θ‖ * ‖z‖ := by
  rw [projection_difference_inner U V θ z hzU hzV]
  exact abs_real_inner_le_norm _ _

private lemma partial_inner_sq_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U V : Submodule ℝ E) (hVU : V ≤ U) (θ z : E)
    (hzU : z ∈ U) (hzV : z ∈ Vᗮ) :
    (inner ℝ θ z) ^ 2 ≤
      (‖U.starProjection θ‖ ^ 2 - ‖V.starProjection θ‖ ^ 2) * ‖z‖ ^ 2 := by
  have hc := projection_difference_cauchy U V θ z hzU hzV
  have hs := sq_le_sq.mpr (hc.trans_eq
    (abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).symm)
  rw [mul_pow] at hs
  have hn := nested_projection_norm_sq U V hVU θ
  have he : ‖U.starProjection θ‖ ^ 2 - ‖V.starProjection θ‖ ^ 2 =
      ‖U.starProjection θ - V.starProjection θ‖ ^ 2 := by linarith
  rwa [he]

private inductive FiniteLaw (α : Type*) where
  | pure (x : α)
  | mix (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (left right : FiniteLaw α)

private noncomputable def FiniteLaw.expect {α : Type*} (T : FiniteLaw α) (f : α → ℝ) : ℝ :=
  match T with
  | .pure x => f x
  | .mix p _ _ l r => p * l.expect f + (1 - p) * r.expect f

private def FiniteLaw.All {α : Type*} (T : FiniteLaw α) (P : α → Prop) : Prop :=
  match T with
  | .pure x => P x
  | .mix _ _ _ l r => l.All P ∧ r.All P

private def FiniteLaw.bind {α β : Type*} (T : FiniteLaw α) (f : α → FiniteLaw β) : FiniteLaw β :=
  match T with
  | .pure x => f x
  | .mix p hp hp1 l r => .mix p hp hp1 (l.bind f) (r.bind f)

private def FiniteLaw.map {α β : Type*} (T : FiniteLaw α) (f : α → β) : FiniteLaw β :=
  T.bind (fun x => .pure (f x))

private lemma FiniteLaw.expect_const {α : Type*} (T : FiniteLaw α) (c : ℝ) :
    T.expect (fun _ => c) = c := by
  induction T with
  | pure x => rfl
  | mix p hp hp1 l r hl hr => simp only [expect, hl, hr]; ring

private lemma FiniteLaw.expect_nonneg {α : Type*} (T : FiniteLaw α) (f : α → ℝ)
    (hf : T.All (fun x => 0 ≤ f x)) : 0 ≤ T.expect f := by
  induction T with
  | pure x => exact hf
  | mix p hp hp1 l r hl hr =>
    exact add_nonneg (mul_nonneg hp (hl hf.1)) (mul_nonneg (sub_nonneg.mpr hp1) (hr hf.2))

private lemma FiniteLaw.expect_mono {α : Type*} (T : FiniteLaw α) (f g : α → ℝ)
    (hfg : T.All (fun x => f x ≤ g x)) : T.expect f ≤ T.expect g := by
  induction T with
  | pure x => exact hfg
  | mix p hp hp1 l r hl hr =>
    exact add_le_add (mul_le_mul_of_nonneg_left (hl hfg.1) hp)
      (mul_le_mul_of_nonneg_left (hr hfg.2) (sub_nonneg.mpr hp1))

private lemma FiniteLaw.all_of_forall {α : Type*} (T : FiniteLaw α) {P : α → Prop}
    (hP : ∀ x, P x) : T.All P := by
  induction T with
  | pure x => exact hP x
  | mix p hp hp1 l r hl hr => exact ⟨hl, hr⟩

private lemma FiniteLaw.all_mono {α : Type*} (T : FiniteLaw α) {P Q : α → Prop}
    (hP : T.All P) (hPQ : ∀ x, P x → Q x) : T.All Q := by
  induction T with
  | pure x => exact hPQ x hP
  | mix p hp hp1 l r hl hr => exact ⟨hl hP.1, hr hP.2⟩

private lemma FiniteLaw.expect_bind {α β : Type*} (T : FiniteLaw α) (f : α → FiniteLaw β)
    (g : β → ℝ) : (T.bind f).expect g = T.expect (fun x => (f x).expect g) := by
  induction T with
  | pure x => rfl
  | mix p hp hp1 l r hl hr => simp only [expect, bind, hl, hr]

private lemma FiniteLaw.expect_map {α β : Type*} (T : FiniteLaw α) (f : α → β)
    (g : β → ℝ) : (T.map f).expect g = T.expect (fun x => g (f x)) := by
  exact T.expect_bind (fun x => .pure (f x)) g

private lemma FiniteLaw.expect_mul_const {α : Type*} (T : FiniteLaw α) (f : α → ℝ) (c : ℝ) :
    T.expect (fun x => f x * c) = T.expect f * c := by
  induction T with
  | pure x => rfl
  | mix p hp hp1 l r hl hr => simp only [expect, hl, hr]; ring

private lemma FiniteLaw.expect_sum {α ι : Type*} [Fintype ι] (T : FiniteLaw α) (f : ι → α → ℝ) :
    T.expect (fun x => ∑ i, f i x) = ∑ i, T.expect (f i) := by
  induction T with
  | pure x => rfl
  | mix p hp hp1 l r hl hr =>
    simp only [expect, hl, hr, Finset.mul_sum, Finset.sum_add_distrib]

private lemma FiniteLaw.all_bind {α β : Type*} (T : FiniteLaw α) (f : α → FiniteLaw β)
    (Q : β → Prop) (hf : ∀ x, (f x).All Q) : (T.bind f).All Q := by
  induction T with
  | pure x => exact hf x
  | mix p hp hp1 l r hl hr => exact ⟨hl, hr⟩

private noncomputable def FiniteLaw.weight {α : Type*} (T : FiniteLaw α) (x : α) : ℝ := by
  classical
  exact T.expect (fun y => if y = x then 1 else 0)

private lemma FiniteLaw.weight_nonneg {α : Type*} (T : FiniteLaw α) (x : α) : 0 ≤ T.weight x := by
  classical
  apply T.expect_nonneg
  apply T.all_of_forall
  intro y
  split_ifs <;> positivity

private lemma FiniteLaw.sum_weights {α : Type*} [Fintype α] (T : FiniteLaw α) :
    ∑ x, T.weight x = 1 := by
  classical
  unfold weight
  rw [← expect_sum]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, expect_const]

private lemma FiniteLaw.expect_eq_sum {α : Type*} [Fintype α] (T : FiniteLaw α) (f : α → ℝ) :
    T.expect f = ∑ x, T.weight x * f x := by
  classical
  simp only [weight, ← expect_mul_const, ← expect_sum]
  congr 1
  funext y
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private inductive ProjectionChain {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Submodule ℝ E → Submodule ℝ E → Type _ where
  | refl (U : Submodule ℝ E) : ProjectionChain U U
  | cons {U V W : Submodule ℝ E} (hVU : V ≤ U) (tail : ProjectionChain V W) : ProjectionChain U W

private lemma ProjectionChain.le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {U V : Submodule ℝ E} (C : ProjectionChain U V) : V ≤ U := by
  induction C with
  | refl U => exact le_rfl
  | cons hVU tail ih => exact ih.trans hVU

private noncomputable def ProjectionChain.variation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {U V : Submodule ℝ E} (C : ProjectionChain U V) (θ v : E) : ℝ :=
  match C with
  | .refl _ => 0
  | @cons _ _ _ _ U W V hWU tail =>
    |inner ℝ θ (U.starProjection v - W.starProjection v)| + tail.variation θ v

private lemma ProjectionChain.variation_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {U V : Submodule ℝ E} (C : ProjectionChain U V) (θ v : E) :
    0 ≤ C.variation θ v := by
  induction C with
  | refl U => exact le_rfl
  | cons hVU tail ih => exact add_nonneg (abs_nonneg _) ih

private lemma ProjectionChain.signed_witness {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {U V : Submodule ℝ E} (C : ProjectionChain U V) (θ v : E) :
    ∃ z : E, z ∈ U ∧ z ∈ Vᗮ ∧
      ‖z‖ ^ 2 ≤ ‖U.starProjection v‖ ^ 2 - ‖V.starProjection v‖ ^ 2 ∧
      inner ℝ θ z = C.variation θ v := by
  induction C with
  | refl U => exact ⟨0, U.zero_mem, Uᗮ.zero_mem, by simp, by simp [variation]⟩
  | @cons U W V hWU tail ih =>
    obtain ⟨z, hzW, hzV, hzn, hzi⟩ := ih
    let w := U.starProjection v - W.starProjection v
    have hwU : w ∈ U := U.sub_mem (U.starProjection_apply_mem v) (hWU (W.starProjection_apply_mem v))
    have hwW : w ∈ Wᗮ := nested_projection_difference_mem_orthogonal U W hWU v
    have hwV : w ∈ Vᗮ := Submodule.orthogonal_le tail.le hwW
    have hwo : inner ℝ w z = 0 := W.inner_left_of_mem_orthogonal hzW hwW
    have hwn : ‖w‖ ^ 2 = ‖U.starProjection v‖ ^ 2 - ‖W.starProjection v‖ ^ 2 := by
      have h := nested_projection_norm_sq U W hWU v
      dsimp [w]
      linarith
    by_cases hiw : 0 ≤ inner ℝ θ w
    · refine ⟨w + z, U.add_mem hwU (hWU hzW), Vᗮ.add_mem hwV hzV, ?_, ?_⟩
      · rw [norm_add_sq_real, hwo, mul_zero, add_zero, hwn]
        linarith
      · rw [inner_add_right, hzi]
        exact congrArg (fun t => t + tail.variation θ v) (abs_of_nonneg hiw).symm
    · refine ⟨-w + z, U.add_mem (U.neg_mem hwU) (hWU hzW),
        Vᗮ.add_mem (Vᗮ.neg_mem hwV) hzV, ?_, ?_⟩
      · rw [norm_add_sq_real, inner_neg_left, hwo, neg_zero, mul_zero, add_zero, norm_neg, hwn]
        linarith
      · rw [inner_add_right, inner_neg_right, hzi]
        exact congrArg (fun t => t + tail.variation θ v)
          (abs_of_nonpos (le_of_not_ge hiw)).symm

private lemma ProjectionChain.variation_sq_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {U V : Submodule ℝ E} (C : ProjectionChain U V) (θ v : E)
    (hv : ‖v‖ ≤ 1) :
    C.variation θ v ^ 2 ≤ ‖U.starProjection θ‖ ^ 2 - ‖V.starProjection θ‖ ^ 2 := by
  obtain ⟨z, hzU, hzV, hzn, hzi⟩ := C.signed_witness θ v
  have hc := partial_inner_sq_bound U V C.le θ z hzU hzV
  rw [hzi] at hc
  have hnU : ‖U.starProjection v‖ ≤ 1 := (U.norm_starProjection_apply_le v).trans hv
  have hnUs : ‖U.starProjection v‖ ^ 2 ≤ 1 := by
    simpa using (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hnU
  have hz1 : ‖z‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖V.starProjection v‖]
  have he : 0 ≤ ‖U.starProjection θ‖ ^ 2 - ‖V.starProjection θ‖ ^ 2 := by
    have hn := nested_projection_norm_sq U V C.le θ
    linarith [sq_nonneg ‖U.starProjection θ - V.starProjection θ‖]
  exact hc.trans (mul_le_of_le_one_right he hz1)

section WalkConstruction

private inductive PhasePath {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → E) (p : ι) : (ι → ℝ) → Type _ where
  | stop (x : ι → ℝ) (hx : ∀ i, |x i| ≤ 1) (hp : p ∉ fractionalCoordinates x) :
      PhasePath v p x
  | step (x : ι → ℝ) (hx : ∀ i, |x i| ≤ 1) (hp : p ∈ fractionalCoordinates x)
      (u : ι → ℝ) (hup : u p = 1) (huf : ∀ i, i ∉ fractionalCoordinates x → u i = 0)
      (hus : ∑ i, u i • v i = pivotResidual v (fractionalCoordinates x) p)
      (δ : ℝ) (next : PhasePath v p (fun i => x i + δ * u i)) : PhasePath v p x

private def PhasePath.endState {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → E} {p : ι} {x : ι → ℝ} (P : PhasePath v p x) : ι → ℝ :=
  match P with
  | .stop x _ _ => x
  | .step _ _ _ _ _ _ _ _ next => next.endState

private lemma PhasePath.cube {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → E} {p : ι} {x : ι → ℝ} (P : PhasePath v p x) :
    ∀ i, |x i| ≤ 1 := by cases P <;> assumption

private lemma PhasePath.endCube {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → E} {p : ι} {x : ι → ℝ} (P : PhasePath v p x) :
    ∀ i, |P.endState i| ≤ 1 := by
  induction P with
  | stop x hx hp => exact hx
  | step x hx hp u hup huf hus δ next ih => exact ih

private lemma PhasePath.pivot_fixed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → E} {p : ι} {x : ι → ℝ} (P : PhasePath v p x) :
    p ∉ fractionalCoordinates P.endState := by
  induction P with
  | stop x hx hp => exact hp
  | step x hx hp u hup huf hus δ next ih => exact ih

private lemma PhasePath.active_subset {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → E} {p : ι} {x : ι → ℝ} (P : PhasePath v p x) :
    fractionalCoordinates P.endState ⊆ fractionalCoordinates x := by
  induction P with
  | stop x hx hp => exact Finset.Subset.refl _
  | step x hx hp u hup huf hus δ next ih =>
    exact ih.trans (fractionalCoordinates_step_subset x u δ huf)

private noncomputable def PhasePath.chain {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → E} {p : ι} {x : ι → ℝ} (P : PhasePath v p x) :
    ProjectionChain (vectorSpan v ((fractionalCoordinates x).erase p))
      (vectorSpan v ((fractionalCoordinates P.endState).erase p)) :=
  match P with
  | .stop _ _ _ => .refl _
  | .step x _hx _hp u _hup huf _hus δ next =>
    .cons (vectorSpan_mono v (Finset.erase_subset_erase p
      (fractionalCoordinates_step_subset x u δ huf))) next.chain

private noncomputable def pivotScalar {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → E) (p : ι) (x : ι → ℝ) (θ : E) : ℝ :=
  inner ℝ θ (pivotResidual v (fractionalCoordinates x) p)

private noncomputable def PhasePath.charge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → E} {p : ι} {x : ι → ℝ}
    (P : PhasePath v p x) (θ : E) : ℝ :=
  match P with
  | .stop _ _ _ => 0
  | .step x _ _ u _ _ _ δ next =>
    |pivotScalar v p (fun i => x i + δ * u i) θ - pivotScalar v p x θ| *
      (|pivotScalar v p x θ| + |pivotScalar v p (fun i => x i + δ * u i) θ|) +
      next.charge θ

private lemma pivotScalar_diff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → E) (p : ι) (x y : ι → ℝ) (θ : E) :
    pivotScalar v p y θ - pivotScalar v p x θ =
      inner ℝ θ ((vectorSpan v ((fractionalCoordinates x).erase p)).starProjection (v p) -
        (vectorSpan v ((fractionalCoordinates y).erase p)).starProjection (v p)) := by
  unfold pivotScalar pivotResidual
  simp only [inner_sub_right]
  ring

private lemma PhasePath.chain_variation_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → E) (p : ι) (x u : ι → ℝ)
    (hx : ∀ i, |x i| ≤ 1) (hp : p ∈ fractionalCoordinates x) (hup : u p = 1)
    (huf : ∀ i, i ∉ fractionalCoordinates x → u i = 0)
    (hus : ∑ i, u i • v i = pivotResidual v (fractionalCoordinates x) p)
    (δ : ℝ) (next : PhasePath v p (fun i => x i + δ * u i)) (θ : E) :
    (PhasePath.step x hx hp u hup huf hus δ next).chain.variation θ (v p) =
      |pivotScalar v p (fun i => x i + δ * u i) θ - pivotScalar v p x θ| +
        next.chain.variation θ (v p) := by
  simp only [PhasePath.chain, ProjectionChain.variation, pivotScalar_diff]
  rfl

private lemma scalar_charge_bound {q r a V e : ℝ}
    (hV : 0 ≤ V) (he : r ^ 2 + e ≤ (|r| + V) ^ 2)
    (ha : a = |r - q|) :
    q ^ 2 + a * (|q| + |r|) + e ≤ (|q| + (a + V)) ^ 2 := by
  subst a
  have hr : |r| ≤ |q| + |r - q| := by
    have hh := abs_add_le q (r - q)
    simpa only [add_sub_cancel] using hh
  have hq0 := abs_nonneg q
  have hr0 := abs_nonneg r
  have hd0 := abs_nonneg (r - q)
  have hsq : |q| ^ 2 = q ^ 2 := sq_abs q
  have hrsq : |r| ^ 2 = r ^ 2 := sq_abs r
  nlinarith [mul_nonneg hd0 (sub_nonneg.mpr hr), mul_nonneg hV (sub_nonneg.mpr hr)]

private lemma PhasePath.charge_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → E} {p : ι} {x : ι → ℝ}
    (P : PhasePath v p x) (θ : E) :
    (pivotScalar v p x θ) ^ 2 + P.charge θ ≤
      (|pivotScalar v p x θ| + P.chain.variation θ (v p)) ^ 2 := by
  induction P with
  | stop x hx hp => simp [charge, chain, ProjectionChain.variation]
  | step x hx hp u hup huf hus δ next ih =>
    rw [chain_variation_step]
    change (pivotScalar v p x θ) ^ 2 +
        (|pivotScalar v p (fun i => x i + δ * u i) θ - pivotScalar v p x θ| *
          (|pivotScalar v p x θ| + |pivotScalar v p (fun i => x i + δ * u i) θ|) +
          next.charge θ) ≤ _
    rw [← add_assoc]
    exact scalar_charge_bound (next.chain.variation_nonneg θ (v p)) ih rfl

private lemma PhasePath.energy_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → E} {p : ι} {x : ι → ℝ}
    (P : PhasePath v p x) (hv : ‖v p‖ ≤ 1) (θ : E) :
    centeredLogBernoulli (x p) (pivotScalar v p x θ) + P.charge θ ≤
      ‖(vectorSpan v (fractionalCoordinates x)).starProjection θ‖ ^ 2 -
        ‖(vectorSpan v (fractionalCoordinates P.endState)).starProjection θ‖ ^ 2 := by
  by_cases hp : p ∈ fractionalCoordinates x
  · let C := ProjectionChain.cons
      (vectorSpan_mono v (Finset.erase_subset p (fractionalCoordinates x))) P.chain
    have hc := C.variation_sq_bound θ (v p) hv
    have hpv : (vectorSpan v (fractionalCoordinates x)).starProjection (v p) = v p :=
      Submodule.starProjection_eq_self_iff.mpr (vector_mem_vectorSpan v hp)
    have hend : (fractionalCoordinates P.endState).erase p = fractionalCoordinates P.endState :=
      Finset.erase_eq_of_notMem P.pivot_fixed
    have hCvar : C.variation θ (v p) = |pivotScalar v p x θ| + P.chain.variation θ (v p) := by
      dsimp [C, ProjectionChain.variation]
      rw [hpv]
      rfl
    rw [hCvar] at hc
    have hendn : ‖(vectorSpan v ((fractionalCoordinates P.endState).erase p)).starProjection θ‖ ^ 2 =
        ‖(vectorSpan v (fractionalCoordinates P.endState)).starProjection θ‖ ^ 2 := by rw [hend]
    rw [hendn] at hc
    have hBern := centeredLogBernoulli_le_sq (P.cube p) (pivotScalar v p x θ)
    exact (add_le_add hBern le_rfl).trans ((P.charge_bound θ).trans hc)
  · cases P with
    | stop x hx hp' =>
      rw [centeredLogBernoulli_at_sign (fixed_coordinate_is_sign x hx hp), PhasePath.charge]
      simp [PhasePath.endState]
    | step x hx hp' u hup huf hus δ next => exact (hp hp').elim

private inductive PhaseTree {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → E) (p : ι) : (ι → ℝ) → Type _ where
  | stop (x : ι → ℝ) (hx : ∀ i, |x i| ≤ 1) (hp : p ∉ fractionalCoordinates x) : PhaseTree v p x
  | step (x : ι → ℝ) (hx : ∀ i, |x i| ≤ 1) (hp : p ∈ fractionalCoordinates x)
      (u : ι → ℝ) (hup : u p = 1) (huf : ∀ i, i ∉ fractionalCoordinates x → u i = 0)
      (hus : ∑ i, u i • v i = pivotResidual v (fractionalCoordinates x) p)
      (δp δm a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hm : a * δp + (1 - a) * δm = 0)
      (left : PhaseTree v p (fun i => x i + δp * u i))
      (right : PhaseTree v p (fun i => x i + δm * u i)) : PhaseTree v p x

private noncomputable def PhaseTree.pathLaw {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → E} {p : ι} {x : ι → ℝ}
    (T : PhaseTree v p x) : FiniteLaw (PhasePath v p x) :=
  match T with
  | .stop x hx hp => .pure (.stop x hx hp)
  | .step x hx hp u hup huf hus δp δm a ha ha1 _hm left right =>
    .mix a ha ha1
      (left.pathLaw.map (PhasePath.step x hx hp u hup huf hus δp))
      (right.pathLaw.map (PhasePath.step x hx hp u hup huf hus δm))

private lemma PhaseTree.cube {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → E} {p : ι} {x : ι → ℝ} (T : PhaseTree v p x) :
    ∀ i, |x i| ≤ 1 := by cases T <;> assumption

private lemma exists_phaseTree {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → E) (p : ι) (x : ι → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    Nonempty (PhaseTree v p x) := by
  generalize hk : (fractionalCoordinates x).card = k
  induction k using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    by_cases hp : p ∈ fractionalCoordinates x
    · obtain ⟨u, hup, huf, hus⟩ := pivot_direction_exists v (fractionalCoordinates x) hp
      have hu : ∀ i, u i ≠ 0 → |x i| < 1 := by
        intro i hi
        by_contra hni
        exact hi (huf i (fun h => hni ((mem_fractionalCoordinates x i).mp h)))
      have hu0 : ∃ i, u i ≠ 0 := ⟨p, by rw [hup]; exact one_ne_zero⟩
      obtain ⟨δp, δm, a, b, hδp, hδm, ha, hb, hab, hm, hxp, hxm, hip, him⟩ :=
        two_cube_steps x u hx hu hu0
      have hkp : (fractionalCoordinates (fun i => x i + δp * u i)).card < k :=
        (fractionalCoordinates_step_card_lt x u δp huf hip).trans_eq hk
      have hkm : (fractionalCoordinates (fun i => x i + δm * u i)).card < k :=
        (fractionalCoordinates_step_card_lt x u δm huf him).trans_eq hk
      obtain ⟨left⟩ := ih _ hkp _ hxp rfl
      obtain ⟨right⟩ := ih _ hkm _ hxm rfl
      have hb' : b = 1 - a := by linarith
      refine ⟨PhaseTree.step x hx hp u hup huf hus δp δm a ha (by linarith) ?_ left right⟩
      rwa [← hb']
    · exact ⟨.stop x hx hp⟩

private noncomputable def discrepancyVector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι]
    (v : ι → E) (x : ι → ℝ) : E := ∑ i, x i • v i

private lemma discrepancyVector_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι]
    (v : ι → E) (x u : ι → ℝ) (δ : ℝ) :
    discrepancyVector v (fun i => x i + δ * u i) = discrepancyVector v x + δ • ∑ i, u i • v i :=
  linear_discrepancy_step v x u δ

private lemma scalar_discrepancy_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → E) (p : ι) (x u : ι → ℝ) (δ : ℝ) (θ : E)
    (hus : ∑ i, u i • v i = pivotResidual v (fractionalCoordinates x) p) :
    inner ℝ θ (discrepancyVector v (fun i => x i + δ * u i)) =
      inner ℝ θ (discrepancyVector v x) + δ * pivotScalar v p x θ := by
  rw [discrepancyVector_step, hus, inner_add_right, real_inner_smul_right]
  rfl

private lemma bernoulli_interpolation_cancel {x δ q p : ℝ}
    (hx : |x| ≤ 1) (hxp : |x + δ| ≤ 1) :
    Real.exp (δ * q + centeredLogBernoulli (x + δ) p - centeredLogBernoulli x q -
      |p - q| * (|q| + |p|)) ≤ 1 + δ * (Real.sinh q / bernoulliExp x q) := by
  have h := centeredLogBernoulli_interpolation (δ := δ) (q := q) (p := p) hx hxp
  rw [Real.exp_sub]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr h

private noncomputable def PhasePath.normalizedExp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → E} {p : ι} {x : ι → ℝ}
    (P : PhasePath v p x) (θ : E) : ℝ :=
  Real.exp (inner ℝ θ (discrepancyVector v P.endState) -
    inner ℝ θ (discrepancyVector v x) -
    centeredLogBernoulli (x p) (pivotScalar v p x θ) - P.charge θ)

private lemma PhasePath.normalizedExp_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → E) (p : ι) (x u : ι → ℝ)
    (hx : ∀ i, |x i| ≤ 1) (hp : p ∈ fractionalCoordinates x) (hup : u p = 1)
    (huf : ∀ i, i ∉ fractionalCoordinates x → u i = 0)
    (hus : ∑ i, u i • v i = pivotResidual v (fractionalCoordinates x) p)
    (δ : ℝ) (next : PhasePath v p (fun i => x i + δ * u i)) (θ : E) :
    (PhasePath.step x hx hp u hup huf hus δ next).normalizedExp θ =
      next.normalizedExp θ *
        Real.exp (δ * pivotScalar v p x θ +
          centeredLogBernoulli (x p + δ)
            (pivotScalar v p (fun i => x i + δ * u i) θ) -
          centeredLogBernoulli (x p) (pivotScalar v p x θ) -
          |pivotScalar v p (fun i => x i + δ * u i) θ - pivotScalar v p x θ| *
            (|pivotScalar v p x θ| + |pivotScalar v p (fun i => x i + δ * u i) θ|)) := by
  unfold normalizedExp
  rw [← Real.exp_add]
  congr 1
  simp only [PhasePath.endState, PhasePath.charge,
    scalar_discrepancy_step v p x u δ θ hus, hup, mul_one]
  ring

private lemma PhaseTree.normalizedExp_expect_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → E} {p : ι} {x : ι → ℝ}
    (T : PhaseTree v p x) (θ : E) :
    T.pathLaw.expect (fun P => P.normalizedExp θ) ≤ 1 := by
  induction T with
  | stop x hx hp =>
    simp only [PhaseTree.pathLaw, FiniteLaw.expect, PhasePath.normalizedExp, PhasePath.endState,
      PhasePath.charge, sub_self, centeredLogBernoulli_at_sign (fixed_coordinate_is_sign x hx hp),
      sub_zero, Real.exp_zero, le_refl]
  | step x hx hp u hup huf hus δp δm a ha ha1 hm left right hl hr =>
    simp only [PhaseTree.pathLaw, FiniteLaw.expect, FiniteLaw.expect_map,
      PhasePath.normalizedExp_step, FiniteLaw.expect_mul_const]
    have hxp : |x p + δp| ≤ 1 := by simpa only [hup, mul_one] using left.cube p
    have hxm : |x p + δm| ≤ 1 := by simpa only [hup, mul_one] using right.cube p
    have hb := bernoulli_interpolation_cancel (q := pivotScalar v p x θ)
      (p := pivotScalar v p (fun i => x i + δp * u i) θ) (hx p) hxp
    have hc := bernoulli_interpolation_cancel (q := pivotScalar v p x θ)
      (p := pivotScalar v p (fun i => x i + δm * u i) θ) (hx p) hxm
    have hleft := (mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le).trans
      (by simpa only [one_mul] using hb)
    have hright := (mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le).trans
      (by simpa only [one_mul] using hc)
    have hsum := add_le_add (mul_le_mul_of_nonneg_left hleft ha)
      (mul_le_mul_of_nonneg_left hright (sub_nonneg.mpr ha1))
    exact hsum.trans_eq (bernoulli_mixture_identity (by ring) hm)

private lemma PhaseTree.exp_energy_expect_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → E} {p : ι} {x : ι → ℝ}
    (T : PhaseTree v p x) (hv : ‖v p‖ ≤ 1) (θ : E) :
    T.pathLaw.expect (fun P => Real.exp (inner ℝ θ (discrepancyVector v P.endState) -
      inner ℝ θ (discrepancyVector v x) +
      ‖(vectorSpan v (fractionalCoordinates P.endState)).starProjection θ‖ ^ 2 -
      ‖(vectorSpan v (fractionalCoordinates x)).starProjection θ‖ ^ 2)) ≤ 1 := by
  apply le_trans (b := T.pathLaw.expect (fun P => P.normalizedExp θ))
  · apply FiniteLaw.expect_mono
    apply FiniteLaw.all_of_forall
    intro P
    apply Real.exp_le_exp.mpr
    have he := P.energy_bound hv θ
    linarith
  · exact T.normalizedExp_expect_le θ

private lemma PhasePath.card_lt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → E} {p : ι} {x : ι → ℝ}
    (P : PhasePath v p x) (hp : p ∈ fractionalCoordinates x) :
    (fractionalCoordinates P.endState).card < (fractionalCoordinates x).card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨P.active_subset, ?_⟩
  intro he
  exact P.pivot_fixed (he ▸ hp)

private noncomputable def walkPotential {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    (v : ι → E) (x : ι → ℝ) (θ : E) : ℝ :=
  inner ℝ θ (discrepancyVector v x) + ‖(vectorSpan v (fractionalCoordinates x)).starProjection θ‖ ^ 2

private lemma PhaseTree.exp_potential {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → E} {p : ι} {x : ι → ℝ}
    (T : PhaseTree v p x) (hv : ‖v p‖ ≤ 1) (θ : E) :
    T.pathLaw.expect (fun P => Real.exp (walkPotential v P.endState θ)) ≤
      Real.exp (walkPotential v x θ) := by
  have h := T.exp_energy_expect_le hv θ
  have he : ∀ P : PhasePath v p x,
      Real.exp (inner ℝ θ (discrepancyVector v P.endState) -
        inner ℝ θ (discrepancyVector v x) +
        ‖(vectorSpan v (fractionalCoordinates P.endState)).starProjection θ‖ ^ 2 -
        ‖(vectorSpan v (fractionalCoordinates x)).starProjection θ‖ ^ 2) =
        Real.exp (walkPotential v P.endState θ) * Real.exp (-walkPotential v x θ) := by
    intro P
    rw [← Real.exp_add]
    congr 1
    unfold walkPotential
    ring
  simp_rw [he] at h
  rw [FiniteLaw.expect_mul_const, Real.exp_neg] at h
  have h' : T.pathLaw.expect (fun P => Real.exp (walkPotential v P.endState θ)) /
      Real.exp (walkPotential v x θ) ≤ 1 := by simpa only [div_eq_mul_inv] using h
  have hh := (div_le_iff₀ (Real.exp_pos _)).mp h'
  simpa only [one_mul] using hh

private lemma exists_rounding_law {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    (v : ι → E) (hv : ∀ i, ‖v i‖ ≤ 1)
    (x : ι → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    ∃ T : FiniteLaw (ι → ℝ),
      T.All (fun y => (∀ i, |y i| ≤ 1) ∧ fractionalCoordinates y = ∅) ∧
      ∀ θ : E, T.expect (fun y => Real.exp (inner ℝ θ (discrepancyVector v y))) ≤
        Real.exp (walkPotential v x θ) := by
  classical
  generalize hk : (fractionalCoordinates x).card = k
  induction k using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    by_cases hA : fractionalCoordinates x = ∅
    · refine ⟨.pure x, ⟨hx, hA⟩, ?_⟩
      intro θ
      simp only [FiniteLaw.expect, walkPotential, hA, vectorSpan, Finset.coe_empty,
        Set.image_empty, Submodule.span_empty, Submodule.starProjection_bot,
        zero_apply, norm_zero, zero_pow (by simp : 2 ≠ 0), add_zero, le_refl]
    · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hA
      obtain ⟨P⟩ := exists_phaseTree v p x hx
      have hrec : ∀ path : PhasePath v p x, ∃ T : FiniteLaw (ι → ℝ),
          T.All (fun y => (∀ i, |y i| ≤ 1) ∧ fractionalCoordinates y = ∅) ∧
          ∀ θ : E, T.expect (fun y => Real.exp (inner ℝ θ (discrepancyVector v y))) ≤
            Real.exp (walkPotential v path.endState θ) := by
        intro path
        exact ih _ ((path.card_lt hp).trans_eq hk) path.endState path.endCube rfl
      choose next hnext hnext_exp using hrec
      refine ⟨P.pathLaw.bind next, FiniteLaw.all_bind _ _ _ hnext, ?_⟩
      intro θ
      rw [FiniteLaw.expect_bind]
      apply le_trans (b := P.pathLaw.expect (fun path => Real.exp (walkPotential v path.endState θ)))
      · exact FiniteLaw.expect_mono _ _ _ (FiniteLaw.all_of_forall _ (fun path => hnext_exp path θ))
      · exact P.exp_potential (hv p) θ

private lemma exists_subgaussian_sign_law {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    (v : ι → E) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ∃ T : FiniteLaw (ι → ℝ), T.All (fun x => ∀ i, x i = 1 ∨ x i = -1) ∧
      ∀ θ : E, T.expect (fun x => Real.exp (inner ℝ θ (discrepancyVector v x))) ≤
        Real.exp (‖θ‖ ^ 2) := by
  classical
  obtain ⟨T, hT, hExp⟩ := exists_rounding_law v hv (fun _ => 0) (fun _ => by simp)
  refine ⟨T, T.all_mono hT ?_, ?_⟩
  · intro x hx i
    apply fixed_coordinate_is_sign x hx.1
    rw [hx.2]
    exact Finset.notMem_empty i
  · intro θ
    apply (hExp θ).trans
    apply Real.exp_le_exp.mpr
    simp only [walkPotential, discrepancyVector, zero_smul, Finset.sum_const_zero,
      inner_zero_right, zero_add]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (Submodule.norm_starProjection_apply_le _ _)

/-- **Subgaussian signing weights from the Gram–Schmidt walk.** Let $E$ be a finite-dimensional
real inner product space and let $v_i$, for $i$ in a finite set $\iota$, be vectors of norm at
most $1$. There are nonnegative weights $w(x)$ on the sign patterns $x : \iota \to \mathrm{Bool}$,
summing to $1$, such that for every $\theta \in E$
$$\sum_x w(x) \exp \Big\langle \theta, \sum_i \sigma_i(x)\, v_i \Big\rangle \le
  \exp \lVert \theta \rVert^2,$$
where $\sigma_i(x) = 1$ if $x_i$ is true and $\sigma_i(x) = -1$ otherwise.

The proof runs the Gram–Schmidt walk of N. Bansal, D. Dadush, S. Garg and S. Lovett (*The
Gram–Schmidt walk: a cure for the Banaszczyk blues*, Theory of Computing 15 (2019)) from the
origin. -/
public theorem exists_subgaussian_coloring_weights {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → E) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ∃ w : (ι → Bool) → ℝ, (∀ x, 0 ≤ w x) ∧ (∑ x, w x = 1) ∧
      ∀ θ : E,
        ∑ x, w x * Real.exp (inner ℝ θ (∑ i, (if x i then (1 : ℝ) else -1) • v i)) ≤
          Real.exp (‖θ‖ ^ 2) := by
  classical
  obtain ⟨T, hsign, hExp⟩ := exists_subgaussian_sign_law v hv
  let encode : (ι → ℝ) → (ι → Bool) := fun x i => if x i = 1 then true else false
  let T' := T.map encode
  refine ⟨T'.weight, T'.weight_nonneg, T'.sum_weights, ?_⟩
  intro θ
  rw [← T'.expect_eq_sum]
  change (T.map encode).expect _ ≤ _
  rw [FiniteLaw.expect_map]
  apply le_trans (b := T.expect (fun x => Real.exp (inner ℝ θ (discrepancyVector v x))))
  · apply T.expect_mono
    apply T.all_mono hsign
    intro x hx
    apply le_of_eq
    congr 2
    apply Finset.sum_congr rfl
    intro i hi
    have he : (if encode x i then (1 : ℝ) else -1) = x i := by
      rcases hx i with h | h
      · simp [encode, h]
      · have hne : (-1 : ℝ) ≠ 1 := by linarith
        simp [encode, h, hne]
    rw [he]
  · exact hExp θ

end WalkConstruction

private noncomputable def signedValue {ι : Type*} (x : ι → Bool) (i : ι) : ℝ := if x i then 1 else -1

private noncomputable def matrixColoring {d n : ℕ} (M : Fin d → Fin n → ℝ) (x : Fin n → Bool) (i : Fin d) : ℝ :=
  ∑ j, signedValue x j * M i j

private lemma signedValue_sq {ι : Type*} (x : ι → Bool) (i : ι) : (signedValue x i) ^ 2 = 1 := by
  unfold signedValue
  cases x i <;> simp

private noncomputable def stackedColumn {d n : ℕ} (M : Fin d → Fin n → ℝ) (j : Fin n) :
    EuclideanSpace ℝ (Fin d ⊕ Fin n) :=
  WithLp.toLp 2 (Sum.elim (fun i => M i j / 2) (fun k => if k = j then (1 / 2 : ℝ) else 0))

private lemma stackedColumn_norm_le {d n : ℕ} (M : Fin d → Fin n → ℝ)
    (hM : ∀ j, ∑ i, M i j ^ 2 ≤ 1) (j : Fin n) : ‖stackedColumn M j‖ ≤ 1 := by
  have hsq : ‖stackedColumn M j‖ ^ 2 = ((∑ i, M i j ^ 2) + 1) / 4 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [stackedColumn, PiLp.toLp_apply, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, div_pow, ite_pow, zero_pow (by simp : 2 ≠ 0)]
    simp only [← Finset.sum_div, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  apply le_of_sq_le_sq (b := (1 : ℝ)) _ zero_le_one
  rw [hsq]
  have h := hM j
  nlinarith

private lemma stacked_inner_top {d n : ℕ} (M : Fin d → Fin n → ℝ) (x : Fin n → Bool)
    (u : Fin d → ℝ) :
    inner ℝ (WithLp.toLp 2 (Sum.elim (fun i => 2 * u i) (fun _ : Fin n => 0)))
      (∑ j, signedValue x j • stackedColumn M j) =
      ∑ i, u i * matrixColoring M x i := by
  rw [inner_sum Finset.univ]
  simp only [PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Fintype.sum_sum_type, stackedColumn, PiLp.smul_apply,
    Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero, smul_eq_mul]
  unfold matrixColoring
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  ring

private lemma stacked_inner_bottom {d n : ℕ} (M : Fin d → Fin n → ℝ) (x : Fin n → Bool)
    (u : Fin n → ℝ) :
    inner ℝ (WithLp.toLp 2 (Sum.elim (fun _ : Fin d => 0) (fun i => 2 * u i)))
      (∑ j, signedValue x j • stackedColumn M j) =
      ∑ i, u i * signedValue x i := by
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [real_inner_smul_right, PiLp.inner_apply, Fintype.sum_sum_type]
  simp only [stackedColumn, PiLp.toLp_apply, RCLike.inner_apply, conj_trivial,
    Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, zero_add]
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j)]
  ring

private lemma stacked_test_norm_top {d n : ℕ} (u : Fin d → ℝ) :
    ‖(WithLp.toLp 2 (Sum.elim (fun i => 2 * u i) (fun _ : Fin n => 0)) :
      EuclideanSpace ℝ (Fin d ⊕ Fin n))‖ ^ 2 = 4 * ∑ i, u i ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    zero_pow (by simp : 2 ≠ 0), Finset.sum_const_zero, add_zero, mul_pow, ← Finset.mul_sum]
  congr 1
  ring

private lemma stacked_test_norm_bottom {d n : ℕ} (u : Fin n → ℝ) :
    ‖(WithLp.toLp 2 (Sum.elim (fun _ : Fin d => 0) (fun i => 2 * u i)) :
      EuclideanSpace ℝ (Fin d ⊕ Fin n))‖ ^ 2 = 4 * ∑ i, u i ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    zero_pow (by simp : 2 ≠ 0), Finset.sum_const_zero, zero_add, mul_pow, ← Finset.mul_sum]
  congr 1
  ring

private lemma exists_joint_subgaussian_weights {d n : ℕ} (M : Fin d → Fin n → ℝ)
    (hM : ∀ j, ∑ i, M i j ^ 2 ≤ 1) :
    ∃ w : (Fin n → Bool) → ℝ, (∀ x, 0 ≤ w x) ∧ (∑ x, w x = 1) ∧
      (∀ u : Fin d → ℝ,
        ∑ x, w x * Real.exp (∑ i, u i * matrixColoring M x i) ≤ Real.exp (4 * ∑ i, u i ^ 2)) ∧
      (∀ u : Fin n → ℝ,
        ∑ x, w x * Real.exp (∑ i, u i * signedValue x i) ≤ Real.exp (4 * ∑ i, u i ^ 2)) := by
  obtain ⟨w, hw, hw1, hExp⟩ := exists_subgaussian_coloring_weights
    (stackedColumn M) (stackedColumn_norm_le M hM)
  change ∀ θ : EuclideanSpace ℝ (Fin d ⊕ Fin n),
    (∑ x, w x * Real.exp (inner ℝ θ (∑ i, signedValue x i • stackedColumn M i))) ≤
      Real.exp (‖θ‖ ^ 2) at hExp
  refine ⟨w, hw, hw1, ?_, ?_⟩
  · intro u
    simpa only [stacked_inner_top, stacked_test_norm_top] using
      hExp (WithLp.toLp 2 (Sum.elim (fun i => 2 * u i) (fun _ : Fin n => 0)))
  · intro u
    simpa only [stacked_inner_bottom, stacked_test_norm_bottom] using
      hExp (WithLp.toLp 2 (Sum.elim (fun _ : Fin d => 0) (fun i => 2 * u i)))

private noncomputable def weightsPMF {α : Type*} [Fintype α] (w : α → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1) : PMF α :=
  PMF.ofFintype (fun x => ENNReal.ofReal (w x)) (by rw [← ENNReal.ofReal_sum_of_nonneg
    (fun x _ => hw x), hw1, ENNReal.ofReal_one])

private lemma weightsPMF_integral {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (f : α → ℝ) : (∫ x, f x ∂(weightsPMF w hw hw1).toMeasure) = ∑ x, w x * f x := by
  rw [PMF.integral_eq_sum]
  simp only [weightsPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw _), smul_eq_mul]

private lemma weightsPMF_event {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (P : α → Prop) [DecidablePred P] :
    (weightsPMF w hw hw1).toMeasure.real {x | P x} = ∑ x, if P x then w x else 0 := by
  have h := weightsPMF_integral w hw hw1 ({x | P x}.indicator (fun _ => (1 : ℝ)))
  rw [integral_indicator (Set.toFinite {x | P x}).measurableSet] at h
  simpa only [setIntegral_const, smul_eq_mul, mul_one, Set.indicator, Set.mem_ofPred_eq,
    mul_ite, mul_one, mul_zero] using h

private lemma finite_subgaussian_upper_tail {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (X : α → ℝ) (hmgf : ∀ s : ℝ, ∑ x, w x * Real.exp (s * X x) ≤ Real.exp (4 * s ^ 2))
    (t : ℝ) (ht : 0 ≤ t) :
    (weightsPMF w hw hw1).toMeasure.real {x | t ≤ X x} ≤ Real.exp (-(t ^ 2) / 16) := by
  let μ := (weightsPMF w hw hw1).toMeasure
  have h := measure_ge_le_exp_mul_mgf (μ := μ) (X := X) t (div_nonneg ht (by positivity) : 0 ≤ t / 8)
    (Integrable.of_finite : Integrable (fun x => Real.exp (t / 8 * X x)) μ)
  apply h.trans
  have he := hmgf (t / 8)
  rw [← weightsPMF_integral w hw hw1] at he
  change (∫ x, Real.exp (t / 8 * X x) ∂μ) ≤ _ at he
  calc
    Real.exp (-(t / 8) * t) * mgf X μ (t / 8) ≤
        Real.exp (-(t / 8) * t) * Real.exp (4 * (t / 8) ^ 2) :=
      mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
    _ = Real.exp (-(t ^ 2) / 16) := by rw [← Real.exp_add]; congr 1; ring

private lemma finite_subgaussian_abs_tail {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (X : α → ℝ) (hmgf : ∀ s : ℝ, ∑ x, w x * Real.exp (s * X x) ≤ Real.exp (4 * s ^ 2))
    (t : ℝ) (ht : 0 ≤ t) :
    (weightsPMF w hw hw1).toMeasure.real {x | t ≤ |X x|} ≤ 2 * Real.exp (-(t ^ 2) / 16) := by
  have hX := finite_subgaussian_upper_tail w hw hw1 X hmgf t ht
  have hnegmgf : ∀ s : ℝ, ∑ x, w x * Real.exp (s * (-X x)) ≤ Real.exp (4 * s ^ 2) := by
    intro s
    simpa only [neg_mul, mul_neg, neg_sq] using hmgf (-s)
  have hY := finite_subgaussian_upper_tail w hw hw1 (fun x => -X x) hnegmgf t ht
  have hset : {x | t ≤ |X x|} ⊆ {x | t ≤ X x} ∪ {x | t ≤ -X x} := by
    intro x hx
    change t ≤ |X x| at hx
    rcases le_abs.mp hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr hx
  have h := (measureReal_mono (μ := (weightsPMF w hw hw1).toMeasure) hset).trans
    (measureReal_union_le _ _)
  linarith

private lemma joint_weights_coloring_tail {n : ℕ}
    (w : (Fin n → Bool) → ℝ) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (hmgf : ∀ u : Fin n → ℝ, ∑ x, w x * Real.exp (∑ i, u i * signedValue x i) ≤
      Real.exp (4 * ∑ i, u i ^ 2)) (u : Fin n → ℝ) (hu : ∑ i, u i ^ 2 ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) :
    (weightsPMF w hw hw1).toMeasure.real {x | t ≤ |∑ i, u i * signedValue x i|} ≤
      2 * Real.exp (-(t ^ 2) / 16) := by
  apply finite_subgaussian_abs_tail w hw hw1 _ _ t ht
  intro s
  have hh := hmgf (fun i => s * u i)
  simp only [mul_pow, ← Finset.mul_sum, mul_assoc] at hh
  apply hh.trans
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg s) hu) (by positivity)

private lemma joint_weights_discrepancy_tail {d n : ℕ} (M : Fin d → Fin n → ℝ)
    (w : (Fin n → Bool) → ℝ) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (hmgf : ∀ u : Fin d → ℝ, ∑ x, w x * Real.exp (∑ i, u i * matrixColoring M x i) ≤
      Real.exp (4 * ∑ i, u i ^ 2)) (u : Fin d → ℝ) (hu : ∑ i, u i ^ 2 ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) :
    (weightsPMF w hw hw1).toMeasure.real {x | t ≤ |∑ i, u i * matrixColoring M x i|} ≤
      2 * Real.exp (-(t ^ 2) / 16) := by
  apply finite_subgaussian_abs_tail w hw hw1 _ _ t ht
  intro s
  have hh := hmgf (fun i => s * u i)
  simp only [mul_pow, ← Finset.mul_sum, mul_assoc] at hh
  apply hh.trans
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg s) hu) (by positivity)

private lemma finite_expect_tail_linear_bound {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (X : α → ℝ) (hX : ∀ x, 0 ≤ X x) (K : ℝ) (hK : 0 < K)
    (ht : ∀ t : ℝ, 0 < t → (weightsPMF w hw hw1).toMeasure.real {x | t < X x} ≤
      2 * Real.exp (-t / K)) : ∑ x, w x * X x ≤ 2 * K := by
  let μ := (weightsPMF w hw hw1).toMeasure
  have hXi : Integrable X μ := Integrable.of_finite
  rw [← weightsPMF_integral w hw hw1 X, hXi.integral_eq_integral_meas_lt (ae_of_all μ hX)]
  have hint : IntegrableOn (fun t : ℝ => 2 * Real.exp (-t / K)) (Set.Ioi 0) := by
    have hh := (integrableOn_exp_mul_Ioi (neg_neg_of_pos (inv_pos.mpr hK)) (0 : ℝ)).const_mul 2
    simpa only [IntegrableOn, div_eq_mul_inv, neg_mul, mul_neg, mul_comm] using hh
  have htaili : Integrable (fun t : ℝ => μ.real {x | t < X x})
      (volume.restrict (Set.Ioi 0)) := by
    apply Integrable.mono' hint
    · have hm : Antitone (fun t : ℝ => μ.real {x | t < X x}) := by
        intro a b hab
        exact measureReal_mono (fun x hx => lt_of_le_of_lt hab hx) (measure_ne_top _ _)
      exact hm.measurable.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht0
      simpa only [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg] using ht t ht0
  apply le_trans (integral_mono_ae htaili hint ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht0
    exact ht t ht0
  · have he : (fun t : ℝ => 2 * Real.exp (-t / K)) = (fun t => 2 * Real.exp ((-K⁻¹) * t)) := by
      funext t
      congr 1
      congr 1
      ring
    rw [he, integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos (inv_pos.mpr hK))]
    simp only [mul_zero, Real.exp_zero, div_neg, neg_div, neg_neg, one_div, inv_inv, le_refl]

private lemma finite_subgaussian_square_expect {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (X : α → ℝ) (hmgf : ∀ s : ℝ, ∑ x, w x * Real.exp (s * X x) ≤ Real.exp (4 * s ^ 2)) :
    ∑ x, w x * (X x) ^ 2 ≤ 32 := by
  have hb := finite_expect_tail_linear_bound w hw hw1 (fun x => (X x) ^ 2)
    (fun x => sq_nonneg (X x)) 16 (by positivity)
  apply le_trans (hb ?_) (by norm_num)
  intro t ht
  have hsub : {x | t < (X x) ^ 2} ⊆ {x | Real.sqrt t ≤ |X x|} := by
    intro x hx
    change t < (X x) ^ 2 at hx
    exact Real.sqrt_le_iff.mpr ⟨abs_nonneg _, by simpa only [sq_abs] using hx.le⟩
  have h := (measureReal_mono (μ := (weightsPMF w hw hw1).toMeasure) hsub).trans
    (finite_subgaussian_abs_tail w hw hw1 X hmgf (Real.sqrt t) (Real.sqrt_nonneg t))
  simpa only [Real.sq_sqrt ht.le] using h

private lemma joint_weights_norm_square_expect {d n : ℕ} (M : Fin d → Fin n → ℝ)
    (w : (Fin n → Bool) → ℝ) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (hmgf : ∀ u : Fin d → ℝ, ∑ x, w x * Real.exp (∑ i, u i * matrixColoring M x i) ≤
      Real.exp (4 * ∑ i, u i ^ 2)) :
    ∑ x, w x * (∑ i, matrixColoring M x i ^ 2) ≤ 32 * (d : ℝ) := by
  classical
  have hi : ∀ i : Fin d, ∑ x, w x * (matrixColoring M x i) ^ 2 ≤ 32 := by
    intro i
    apply finite_subgaussian_square_expect w hw hw1
    intro s
    have hh := hmgf (fun j => if j = i then s else 0)
    simpa only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ite_pow, zero_pow (by simp : 2 ≠ 0)] using hh
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    ∑ i : Fin d, ∑ x, w x * matrixColoring M x i ^ 2 ≤ ∑ _ : Fin d, (32 : ℝ) :=
      Finset.sum_le_sum (fun i _ => hi i)
    _ = 32 * (d : ℝ) := by simp [mul_comm]

/-! ## Gaussian row laws and pair estimates -/

private noncomputable def gaussianRowLaw (n : ℕ) (v : NNReal) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 v)

private instance gaussianRowLaw_probability (n : ℕ) (v : NNReal) : IsProbabilityMeasure (gaussianRowLaw n v) := by
  unfold gaussianRowLaw
  infer_instance

private noncomputable def rowLinearForm {n : ℕ} (a : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i, a i • ContinuousLinearMap.proj i

private lemma rowLinearForm_apply {n : ℕ} (a r : Fin n → ℝ) : rowLinearForm a r = ∑ i, a i * r i := by
  simp only [rowLinearForm, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]

private lemma gaussianRow_eval_law (n : ℕ) (v : NNReal) (i : Fin n) :
    HasLaw (fun r : Fin n → ℝ => r i) (gaussianReal 0 v) (gaussianRowLaw n v) :=
  (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 v) i).hasLaw

private lemma gaussianRow_joint_law (n : ℕ) (v : NNReal) :
    HasGaussianLaw (fun r : Fin n → ℝ => r) (gaussianRowLaw n v) := by
  have hi : iIndepFun (fun i (r : Fin n → ℝ) => r i) (gaussianRowLaw n v) :=
    iIndepFun_pi (fun _ => aemeasurable_id)
  exact hi.hasGaussianLaw (fun i => (gaussianRow_eval_law n v i).hasGaussianLaw)

private lemma gaussianRow_linear_gaussian {n : ℕ} (v : NNReal) (a : Fin n → ℝ) :
    HasGaussianLaw (fun r : Fin n → ℝ => ∑ i, a i * r i) (gaussianRowLaw n v) := by
  simpa only [rowLinearForm_apply] using (gaussianRow_joint_law n v).map_fun (rowLinearForm a)

private lemma gaussianRow_linear_integral {n : ℕ} (v : NNReal) (a : Fin n → ℝ) :
    (∫ r, ∑ i, a i * r i ∂gaussianRowLaw n v) = 0 := by
  rw [integral_finsetSum]
  · simp only [integral_const_mul, (gaussianRow_eval_law n v _).integral_eq,
      integral_id_gaussianReal, mul_zero, Finset.sum_const_zero]
  · intro i hi
    exact (gaussianRow_eval_law n v i).hasGaussianLaw.integrable.const_mul (a i)

private lemma gaussianRow_linear_variance {n : ℕ} (v : NNReal) (a : Fin n → ℝ) :
    variance (fun r : Fin n → ℝ => ∑ i, a i * r i) (gaussianRowLaw n v) =
      (v : ℝ) * ∑ i, a i ^ 2 := by
  have hi (i : Fin n) : MemLp (fun t : ℝ => a i * t) 2 (gaussianReal 0 v) :=
    (memLp_id_gaussianReal (μ := 0) (v := v) 2).const_mul (a i)
  have h := variance_sum_pi hi
  have he : (∑ i : Fin n, fun r : Fin n → ℝ => a i * r i) =
      (fun r : Fin n → ℝ => ∑ i, a i * r i) := by ext r; simp
  rw [he] at h
  unfold gaussianRowLaw
  rw [h]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [variance_const_mul (a i) (fun t : ℝ => t) (gaussianReal 0 v), variance_fun_id_gaussianReal,
    mul_comm]

private lemma gaussianRow_linear_law {n : ℕ} (v : NNReal) (a : Fin n → ℝ) :
    HasLaw (fun r : Fin n → ℝ => ∑ i, a i * r i)
      (gaussianReal 0 (Real.toNNReal ((v : ℝ) * ∑ i, a i ^ 2))) (gaussianRowLaw n v) := by
  refine ⟨(gaussianRow_linear_gaussian v a).aemeasurable, ?_⟩
  rw [(gaussianRow_linear_gaussian v a).map_eq_gaussianReal,
    gaussianRow_linear_integral, gaussianRow_linear_variance]

private lemma gaussianRow_covariance {n : ℕ} (v : NNReal) (a b : Fin n → ℝ) :
    covariance (fun r : Fin n → ℝ => ∑ i, a i * r i) (fun r => ∑ i, b i * r i)
      (gaussianRowLaw n v) = (v : ℝ) * ∑ i, a i * b i := by
  have hX (i : Fin n) : MemLp (fun r : Fin n → ℝ => a i * r i) 2 (gaussianRowLaw n v) :=
    (gaussianRow_eval_law n v i).hasGaussianLaw.memLp_two.const_mul (a i)
  have hY (i : Fin n) : MemLp (fun r : Fin n → ℝ => b i * r i) 2 (gaussianRowLaw n v) :=
    (gaussianRow_eval_law n v i).hasGaussianLaw.memLp_two.const_mul (b i)
  rw [covariance_fun_sum_fun_sum hX hY]
  have hind : iIndepFun (fun i (r : Fin n → ℝ) => r i) (gaussianRowLaw n v) :=
    iIndepFun_pi (fun _ => aemeasurable_id)
  simp only [covariance_const_mul_left, covariance_const_mul_right]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single i]
  · rw [covariance_self (gaussianRow_eval_law n v i).aemeasurable,
      (gaussianRow_eval_law n v i).variance_eq, variance_id_gaussianReal]
    ring
  · intro j hj hji
    rw [(hind.indepFun (Ne.symm hji)).covariance_eq_zero
      ((gaussianRow_eval_law n v i).hasGaussianLaw.memLp_two)
      ((gaussianRow_eval_law n v j).hasGaussianLaw.memLp_two), mul_zero, mul_zero]
  · intro hni
    exact (hni (Finset.mem_univ i)).elim

private lemma gaussianRow_pair_gaussian {n : ℕ} (v : NNReal) (a b : Fin n → ℝ) :
    HasGaussianLaw (fun r : Fin n → ℝ => (∑ i, a i * r i, ∑ i, b i * r i))
      (gaussianRowLaw n v) := by
  simpa only [ContinuousLinearMap.prod_apply, rowLinearForm_apply] using
    (gaussianRow_joint_law n v).map_fun ((rowLinearForm a).prod (rowLinearForm b))

private lemma gaussianRow_orthogonal_pair_law {n : ℕ} (v : NNReal) (a b : Fin n → ℝ)
    (hab : ∑ i, a i * b i = 0) :
    HasLaw (fun r : Fin n → ℝ => (∑ i, a i * r i, ∑ i, b i * r i))
      ((gaussianReal 0 (Real.toNNReal ((v : ℝ) * ∑ i, a i ^ 2))).prod
        (gaussianReal 0 (Real.toNNReal ((v : ℝ) * ∑ i, b i ^ 2)))) (gaussianRowLaw n v) := by
  have hi := (gaussianRow_pair_gaussian v a b).indepFun_of_covariance_eq_zero
    (by rw [gaussianRow_covariance, hab, mul_zero])
  exact hi.hasLaw_prod (gaussianRow_linear_law v a) (gaussianRow_linear_law v b)

private lemma finite_weighted_markov {α : Type*} [Fintype α] (w X : α → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hX : ∀ x, 0 ≤ X x) (r : ℝ) (hr : 0 < r) :
    (∑ x, if r ≤ X x then w x else 0) ≤ (∑ x, w x * X x) / r := by
  classical
  rw [le_div_iff₀ hr, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x hx
  by_cases hrx : r ≤ X x
  · rw [ite_eq_left hrx]
    exact mul_le_mul_of_nonneg_left hrx (hw x)
  · rw [ite_eq_right hrx, zero_mul]
    exact mul_nonneg (hw x) (hX x)

private lemma finite_weighted_good_mass {α : Type*} [Fintype α] (w X : α → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1) (hX : ∀ x, 0 ≤ X x)
    (B : ℝ) (hB : 0 < B) (hmean : ∑ x, w x * X x ≤ B) :
    1 / 2 ≤ ∑ x, if X x < 2 * B then w x else 0 := by
  classical
  have hbad := finite_weighted_markov w X hw hX (2 * B) (by positivity)
  have hsum : (∑ x, if X x < 2 * B then w x else 0) +
      (∑ x, if 2 * B ≤ X x then w x else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← hw1]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases h : X x < 2 * B
    · rw [ite_eq_left h, ite_eq_right (not_le.mpr h), add_zero]
    · rw [ite_eq_right h, ite_eq_left (le_of_not_gt h), zero_add]
  have hbad' : (∑ x, if 2 * B ≤ X x then w x else 0) ≤ 1 / 2 := by
    apply hbad.trans
    rw [div_le_iff₀ (show 0 < 2 * B by positivity)]
    nlinarith
  linarith

private noncomputable def conditionWeights {α : Type*} [Fintype α]
    (w : α → ℝ) (P : α → Prop) [DecidablePred P] (x : α) : ℝ :=
  if P x then w x / (∑ y, if P y then w y else 0) else 0

private lemma conditionWeights_nonneg {α : Type*} [Fintype α]
    (w : α → ℝ) (P : α → Prop) [DecidablePred P] (hw : ∀ x, 0 ≤ w x) (x : α) :
    0 ≤ conditionWeights w P x := by
  classical
  unfold conditionWeights
  split_ifs
  · apply div_nonneg (hw x)
    exact Finset.sum_nonneg (fun y _ => by split_ifs <;> first | exact hw y | exact le_rfl)
  · exact le_rfl

private lemma conditionWeights_sum {α : Type*} [Fintype α]
    (w : α → ℝ) (P : α → Prop) [DecidablePred P]
    (hP : 0 < ∑ y, if P y then w y else 0) :
    ∑ x, conditionWeights w P x = 1 := by
  classical
  unfold conditionWeights
  have he : ∀ x, (if P x then w x / (∑ y, if P y then w y else 0) else 0) =
      (if P x then w x else 0) / (∑ y, if P y then w y else 0) := by
    intro x
    split_ifs <;> simp
  simp_rw [he]
  rw [← Finset.sum_div, div_self hP.ne']

private lemma conditionWeights_support {α : Type*} [Fintype α]
    (w : α → ℝ) (P : α → Prop) [DecidablePred P] {x : α} (hx : conditionWeights w P x ≠ 0) : P x := by
  classical
  by_contra h
  exact hx (by simp only [conditionWeights, h, ite_false])

private lemma conditionWeights_expect_le {α : Type*} [Fintype α]
    (w : α → ℝ) (P : α → Prop) [DecidablePred P] (f : α → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hf : ∀ x, 0 ≤ f x)
    (hP : 0 < ∑ y, if P y then w y else 0) :
    ∑ x, conditionWeights w P x * f x ≤
      (∑ x, w x * f x) / (∑ y, if P y then w y else 0) := by
  classical
  rw [le_div_iff₀ hP, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x hx
  unfold conditionWeights
  by_cases hp : P x
  · rw [ite_eq_left hp]
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hP.ne']
  · rw [ite_eq_right hp, zero_mul, zero_mul]
    exact mul_nonneg (hw x) (hf x)

private lemma gaussianPDFReal_center_ratio (v : NNReal) (a t : ℝ) :
    gaussianPDFReal 0 v t = gaussianPDFReal 0 v a * Real.exp ((a ^ 2 - t ^ 2) / (2 * (v : ℝ))) := by
  unfold gaussianPDFReal
  simp only [sub_zero]
  rw [mul_assoc ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹), ← Real.exp_add]
  congr 1
  congr 1
  ring

private lemma square_difference_bound (a t ε : ℝ) (hε : 0 ≤ ε) (ht : |t - a| ≤ ε) :
    |a ^ 2 - t ^ 2| ≤ ε * (2 * |a| + ε) := by
  have hta : |t| ≤ |a| + ε := by
    calc
      |t| = |a + (t - a)| := by congr 1; ring
      _ ≤ |a| + |t - a| := abs_add_le _ _
      _ ≤ |a| + ε := add_le_add le_rfl ht
  calc
    |a ^ 2 - t ^ 2| = |a - t| * |a + t| := by rw [← abs_mul]; congr 1; ring
    _ = |t - a| * |a + t| := by rw [abs_sub_comm a t]
    _ ≤ ε * (|a| + |t|) := mul_le_mul ht (abs_add_le _ _) (abs_nonneg _) hε
    _ ≤ ε * (2 * |a| + ε) := mul_le_mul_of_nonneg_left (by linarith) hε

private lemma gaussianPDFReal_local_bounds {v : NNReal} (hv : v ≠ 0) (a ε t : ℝ)
    (hε : 0 ≤ ε) (ht : |t - a| ≤ ε) :
    gaussianPDFReal 0 v a * Real.exp (-(ε * (2 * |a| + ε) / (2 * (v : ℝ)))) ≤ gaussianPDFReal 0 v t ∧
      gaussianPDFReal 0 v t ≤ gaussianPDFReal 0 v a * Real.exp (ε * (2 * |a| + ε) / (2 * (v : ℝ))) := by
  have hv0 : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hs := abs_le.mp (square_difference_bound a t ε hε ht)
  rw [gaussianPDFReal_center_ratio v a t]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (gaussianPDFReal_nonneg _ _ _)
    apply Real.exp_le_exp.mpr
    rw [← neg_div]
    exact div_le_div_of_nonneg_right hs.1 (by positivity)
  · apply mul_le_mul_of_nonneg_left _ (gaussianPDFReal_nonneg _ _ _)
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right hs.2 (by positivity)

private lemma gaussianReal_interval_bounds {v : NNReal} (hv : v ≠ 0) (a ε : ℝ) (hε : 0 < ε) :
    2 * ε * gaussianPDFReal 0 v a * Real.exp (-(ε * (2 * |a| + ε) / (2 * (v : ℝ)))) ≤
        (gaussianReal 0 v).real (Set.Icc (a - ε) (a + ε)) ∧
      (gaussianReal 0 v).real (Set.Icc (a - ε) (a + ε)) ≤
        2 * ε * gaussianPDFReal 0 v a * Real.exp (ε * (2 * |a| + ε) / (2 * (v : ℝ))) := by
  have hprob : (gaussianReal 0 v).real (Set.Icc (a - ε) (a + ε)) =
      ∫ t in Set.Icc (a - ε) (a + ε), gaussianPDFReal 0 v t := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 hv,
      ENNReal.toReal_ofReal (integral_nonneg (fun t => gaussianPDFReal_nonneg _ _ _))]
  have hvol : (volume : Measure ℝ).real (Set.Icc (a - ε) (a + ε)) = 2 * ε := by
    rw [Real.volume_real_Icc]
    have he : a + ε - (a - ε) = 2 * ε := by ring
    rw [he, max_eq_left (by positivity)]
  have hpt : ∀ t ∈ Set.Icc (a - ε) (a + ε), |t - a| ≤ ε := by
    intro t ht
    apply abs_le.mpr
    constructor <;> linarith [ht.1, ht.2]
  rw [hprob]
  have hint := (integrable_gaussianPDFReal 0 v).integrableOn (s := Set.Icc (a - ε) (a + ε))
  have hconst (c : ℝ) : IntegrableOn (fun _ : ℝ => c) (Set.Icc (a - ε) (a + ε)) := by
    exact integrableOn_const isCompact_Icc.measure_ne_top
  constructor
  · have h := integral_mono_ae
      (hconst (gaussianPDFReal 0 v a * Real.exp (-(ε * (2 * |a| + ε) / (2 * (v : ℝ)))))) hint
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          exact (gaussianPDFReal_local_bounds hv a ε t hε.le (hpt t ht)).1)
    simpa only [setIntegral_const, smul_eq_mul, hvol, mul_assoc] using h
  · have h := integral_mono_ae hint
      (hconst (gaussianPDFReal 0 v a * Real.exp (ε * (2 * |a| + ε) / (2 * (v : ℝ)))))
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          exact (gaussianPDFReal_local_bounds hv a ε t hε.le (hpt t ht)).2)
    simpa only [setIntegral_const, smul_eq_mul, hvol, mul_assoc] using h

private lemma bounded_joint_subgaussian_weights {d n : ℕ} (hd : 0 < d)
    (M : Fin d → Fin n → ℝ) (hM : ∀ j, ∑ i, M i j ^ 2 ≤ 1) :
    ∃ w : (Fin n → Bool) → ℝ, (∀ x, 0 ≤ w x) ∧ (∑ x, w x = 1) ∧
      (∀ x, w x ≠ 0 → ∑ i, matrixColoring M x i ^ 2 ≤ 64 * (d : ℝ)) ∧
      (∀ u : Fin n → ℝ, ∀ t : ℝ, 0 ≤ t → ∑ i, u i ^ 2 ≤ 1 →
        (∑ x, if t ≤ |∑ i, u i * signedValue x i| then w x else 0) ≤
          4 * Real.exp (-(t ^ 2) / 16)) ∧
      (∀ u : Fin d → ℝ, ∀ t : ℝ, 0 ≤ t → ∑ i, u i ^ 2 ≤ 1 →
        (∑ x, if t ≤ |∑ i, u i * matrixColoring M x i| then w x else 0) ≤
          4 * Real.exp (-(t ^ 2) / 16)) := by
  classical
  obtain ⟨w0, hw0, hw01, htop, hbot⟩ := exists_joint_subgaussian_weights M hM
  let X : (Fin n → Bool) → ℝ := fun x => ∑ i, matrixColoring M x i ^ 2
  let P : (Fin n → Bool) → Prop := fun x => X x < 64 * (d : ℝ)
  let m : ℝ := ∑ x, if P x then w0 x else 0
  have hm : 1 / 2 ≤ m := by
    have h := finite_weighted_good_mass w0 X hw0 hw01
      (fun x => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      (32 * (d : ℝ)) (mul_pos (by positivity) (Nat.cast_pos.mpr hd))
      (joint_weights_norm_square_expect M w0 hw0 hw01 htop)
    have he : (2 : ℝ) * (32 * (d : ℝ)) = 64 * (d : ℝ) := by ring
    rwa [he] at h
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  let w := conditionWeights w0 P
  have hw : ∀ x, 0 ≤ w x := conditionWeights_nonneg w0 P hw0
  have hw1 : ∑ x, w x = 1 := conditionWeights_sum w0 P hm0
  have hcond (Q : (Fin n → Bool) → Prop) [DecidablePred Q] :
      (∑ x, if Q x then w x else 0) ≤ 2 * (∑ x, if Q x then w0 x else 0) := by
    let f : (Fin n → Bool) → ℝ := fun x => if Q x then 1 else 0
    have he := conditionWeights_expect_le w0 P f hw0
      (fun x => by dsimp [f]; split_ifs <;> positivity) hm0
    have he' : (∑ x, if Q x then w x else 0) ≤ (∑ x, if Q x then w0 x else 0) / m := by
      simpa only [f, mul_ite, mul_one, mul_zero] using he
    apply he'.trans
    rw [div_le_iff₀ hm0]
    have hs : 0 ≤ ∑ x, if Q x then w0 x else 0 :=
      Finset.sum_nonneg (fun x _ => by split_ifs <;> first | exact hw0 x | exact le_rfl)
    nlinarith
  refine ⟨w, hw, hw1, ?_, ?_, ?_⟩
  · intro x hx
    exact (conditionWeights_support w0 P hx).le
  · intro u t ht hu
    have h := joint_weights_coloring_tail w0 hw0 hw01 hbot u hu t ht
    rw [weightsPMF_event] at h
    have hc := hcond (fun x => t ≤ |∑ i, u i * signedValue x i|)
    linarith
  · intro u t ht hu
    have h := joint_weights_discrepancy_tail M w0 hw0 hw01 htop u hu t ht
    rw [weightsPMF_event] at h
    have hc := hcond (fun x => t ≤ |∑ i, u i * matrixColoring M x i|)
    linarith

private lemma gaussianPDFReal_variance_ratio {v : NNReal} (hv : v ≠ 0)
    (e s t : ℝ) (he : |e| ≤ 1 / 2) :
    gaussianPDFReal (e * s) (Real.toNNReal ((v : ℝ) * (1 - e ^ 2))) t =
      gaussianPDFReal 0 v t * (Real.sqrt (1 - e ^ 2))⁻¹ *
        Real.exp ((2 * e * s * t - e ^ 2 * (s ^ 2 + t ^ 2)) /
          (2 * (v : ℝ) * (1 - e ^ 2))) := by
  have he2 : e ^ 2 ≤ 1 / 4 := by
    have h := (sq_le_sq₀ (abs_nonneg e) (show (0 : ℝ) ≤ 1 / 2 by positivity)).mpr he
    norm_num at h
    exact h
  have hq : 0 < 1 - e ^ 2 := by linarith
  have hv0 : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hvq : 0 ≤ (v : ℝ) * (1 - e ^ 2) := (mul_pos hv0 hq).le
  unfold gaussianPDFReal
  rw [Real.coe_toNNReal _ hvq]
  have hsqrt : Real.sqrt (2 * Real.pi * ((v : ℝ) * (1 - e ^ 2))) =
      Real.sqrt (2 * Real.pi * (v : ℝ)) * Real.sqrt (1 - e ^ 2) := by
    rw [← mul_assoc, Real.sqrt_mul (by positivity)]
  rw [hsqrt, mul_inv_rev]
  simp only [sub_zero]
  have hexp : -(t - e * s) ^ 2 / (2 * ((v : ℝ) * (1 - e ^ 2))) =
      -(t ^ 2) / (2 * (v : ℝ)) +
        (2 * e * s * t - e ^ 2 * (s ^ 2 + t ^ 2)) / (2 * (v : ℝ) * (1 - e ^ 2)) := by
    field_simp
    ring
  rw [hexp, Real.exp_add]
  ring

private lemma inverse_sqrt_corr_bound (e : ℝ) (he : |e| ≤ 1 / 2) :
    (Real.sqrt (1 - e ^ 2))⁻¹ ≤ Real.exp (e ^ 2) := by
  have he2 : e ^ 2 ≤ 1 / 4 := by
    have h := (sq_le_sq₀ (abs_nonneg e) (show (0 : ℝ) ≤ 1 / 2 by positivity)).mpr he
    norm_num at h
    exact h
  have hq : 0 < 1 - e ^ 2 := by linarith
  have hlog : -Real.log (1 - e ^ 2) ≤ 2 * e ^ 2 := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hq)
    rw [Real.log_inv] at h
    have hh : (1 - e ^ 2)⁻¹ - 1 ≤ 2 * e ^ 2 := by
      rw [sub_le_iff_le_add, ← one_div, div_le_iff₀ hq]
      nlinarith [sq_nonneg e, mul_nonneg (sq_nonneg e) (show 0 ≤ 1 / 2 - e ^ 2 by linarith)]
    exact h.trans hh
  apply Real.le_exp_of_log_le
  rw [Real.log_inv, Real.log_sqrt hq.le]
  linarith

private lemma product_center_error (a b s t ε : ℝ) (hε : 0 ≤ ε)
    (hs : |s - a| ≤ ε) (ht : |t - b| ≤ ε) :
    |s * t - a * b| ≤ ε * (|a| + |b| + ε) := by
  have hsabs : |s| ≤ |a| + ε := by
    calc
      |s| = |a + (s - a)| := by congr 1; ring
      _ ≤ |a| + |s - a| := abs_add_le _ _
      _ ≤ |a| + ε := add_le_add le_rfl hs
  calc
    |s * t - a * b| = |s * (t - b) + (s - a) * b| := by congr 1; ring
    _ ≤ |s * (t - b)| + |(s - a) * b| := abs_add_le _ _
    _ = |s| * |t - b| + |s - a| * |b| := by rw [abs_mul, abs_mul]
    _ ≤ (|a| + ε) * ε + ε * |b| := add_le_add
      (mul_le_mul hsabs ht (abs_nonneg _) (add_nonneg (abs_nonneg _) hε))
      (mul_le_mul_of_nonneg_right hs (abs_nonneg _))
    _ = ε * (|a| + |b| + ε) := by ring

private lemma gaussianPDFReal_conditional_bound {v : NNReal} (hv : v ≠ 0)
    (e a b s t ε : ℝ) (he : |e| ≤ 1 / 2) (hε : 0 ≤ ε)
    (hs : |s - a| ≤ ε) (ht : |t - b| ≤ ε) :
    gaussianPDFReal (e * s) (Real.toNNReal ((v : ℝ) * (1 - e ^ 2))) t ≤
      gaussianPDFReal 0 v t *
        Real.exp (e ^ 2 + e * a * b / ((v : ℝ) * (1 - e ^ 2)) +
          (2 * ε / (v : ℝ)) * (|a| + |b| + ε)) := by
  have hv0 : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have he2 : e ^ 2 ≤ 1 / 4 := by
    have h := (sq_le_sq₀ (abs_nonneg e) (show (0 : ℝ) ≤ 1 / 2 by positivity)).mpr he
    norm_num at h
    exact h
  have hq : 0 < 1 - e ^ 2 := by linarith
  have hq2 : 1 / 2 ≤ 1 - e ^ 2 := by linarith
  have hprod := product_center_error a b s t ε hε hs ht
  have herror : e * (s * t - a * b) ≤ ε * (|a| + |b| + ε) := by
    calc
      e * (s * t - a * b) ≤ |e * (s * t - a * b)| := le_abs_self _
      _ = |e| * |s * t - a * b| := abs_mul _ _
      _ ≤ 1 * (ε * (|a| + |b| + ε)) :=
        mul_le_mul (he.trans (by norm_num)) hprod (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hpow :
      (2 * e * s * t - e ^ 2 * (s ^ 2 + t ^ 2)) / (2 * (v : ℝ) * (1 - e ^ 2)) ≤
      e * a * b / ((v : ℝ) * (1 - e ^ 2)) + (2 * ε / (v : ℝ)) * (|a| + |b| + ε) := by
    have hn : 0 ≤ e ^ 2 * (s ^ 2 + t ^ 2) := mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hp0 : 0 ≤ ε * (|a| + |b| + ε) := mul_nonneg hε (by positivity)
    apply (div_le_iff₀ (show 0 < 2 * (v : ℝ) * (1 - e ^ 2) by positivity)).mpr
    field_simp
    nlinarith [mul_nonneg hp0 (sub_nonneg.mpr hq2)]
  rw [gaussianPDFReal_variance_ratio hv e s t he]
  calc
    gaussianPDFReal 0 v t * (Real.sqrt (1 - e ^ 2))⁻¹ *
        Real.exp ((2 * e * s * t - e ^ 2 * (s ^ 2 + t ^ 2)) / (2 * (v : ℝ) * (1 - e ^ 2))) ≤
        gaussianPDFReal 0 v t * Real.exp (e ^ 2) *
          Real.exp ((2 * e * s * t - e ^ 2 * (s ^ 2 + t ^ 2)) / (2 * (v : ℝ) * (1 - e ^ 2))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (inverse_sqrt_corr_bound e he)
        (gaussianPDFReal_nonneg _ _ _)) (Real.exp_pos _).le
    _ ≤ gaussianPDFReal 0 v t * Real.exp (e ^ 2) *
        Real.exp (e * a * b / ((v : ℝ) * (1 - e ^ 2)) +
          (2 * ε / (v : ℝ)) * (|a| + |b| + ε)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hpow)
        (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (Real.exp_pos _).le)
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma conditional_gaussian_interval_bound {v : NNReal} (hv : v ≠ 0)
    (e a b s ε : ℝ) (he : |e| ≤ 1 / 2) (hε : 0 ≤ ε) (hs : |s - a| ≤ ε) :
    (gaussianReal (e * s) (Real.toNNReal ((v : ℝ) * (1 - e ^ 2)))).real
      (Set.Icc (b - ε) (b + ε)) ≤
        Real.exp (e ^ 2 + e * a * b / ((v : ℝ) * (1 - e ^ 2)) +
          (2 * ε / (v : ℝ)) * (|a| + |b| + ε)) *
        (gaussianReal 0 v).real (Set.Icc (b - ε) (b + ε)) := by
  have hv0 : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have he2 : e ^ 2 ≤ 1 / 4 := by
    have h := (sq_le_sq₀ (abs_nonneg e) (show (0 : ℝ) ≤ 1 / 2 by positivity)).mpr he
    norm_num at h
    exact h
  have hq : 0 < 1 - e ^ 2 := by linarith
  have hvq : Real.toNNReal ((v : ℝ) * (1 - e ^ 2)) ≠ 0 :=
    (Real.toNNReal_pos.mpr (mul_pos hv0 hq)).ne'
  have hprob (m : ℝ) (u : NNReal) (hu : u ≠ 0) :
      (gaussianReal m u).real (Set.Icc (b - ε) (b + ε)) =
        ∫ t in Set.Icc (b - ε) (b + ε), gaussianPDFReal m u t := by
    rw [measureReal_def, gaussianReal_apply_eq_integral m hu,
      ENNReal.toReal_ofReal (integral_nonneg (fun _ => gaussianPDFReal_nonneg _ _ _))]
  rw [hprob _ _ hvq, hprob _ _ hv, ← integral_const_mul]
  apply integral_mono_ae (integrable_gaussianPDFReal _ _).integrableOn
    ((integrable_gaussianPDFReal _ _).integrableOn.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have ht' : |t - b| ≤ ε := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  simpa only [mul_comm] using gaussianPDFReal_conditional_bound hv e a b s t ε he hε hs ht'

private lemma product_slice_bound {μ ν ν₀ : Measure ℝ} [IsProbabilityMeasure ν]
    (A B : Set ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B) (e c : ℝ)
    (hb : ∀ s ∈ A, ν {t | e * s + t ∈ B} ≤ ENNReal.ofReal c * ν₀ B) :
    (μ.prod ν) {p : ℝ × ℝ | p.1 ∈ A ∧ e * p.1 + p.2 ∈ B} ≤
      ENNReal.ofReal c * (μ A * ν₀ B) := by
  classical
  have hset : MeasurableSet {p : ℝ × ℝ | p.1 ∈ A ∧ e * p.1 + p.2 ∈ B} :=
    (hA.preimage measurable_fst).inter (hB.preimage (by fun_prop))
  rw [Measure.prod_apply hset]
  have hpoint (s : ℝ) :
      ν (Prod.mk s ⁻¹' {p : ℝ × ℝ | p.1 ∈ A ∧ e * p.1 + p.2 ∈ B}) ≤
        A.indicator (fun _ => ENNReal.ofReal c * ν₀ B) s := by
    by_cases hs : s ∈ A
    · rw [Set.indicator_of_mem hs]
      have he : Prod.mk s ⁻¹' {p : ℝ × ℝ | p.1 ∈ A ∧ e * p.1 + p.2 ∈ B} =
          {t | e * s + t ∈ B} := by ext; simp [hs]
      rw [he]
      exact hb s hs
    · rw [Set.indicator_of_notMem hs]
      have he : Prod.mk s ⁻¹' {p : ℝ × ℝ | p.1 ∈ A ∧ e * p.1 + p.2 ∈ B} = ∅ := by ext; simp [hs]
      rw [he, measure_empty]
  apply (lintegral_mono hpoint).trans
  rw [lintegral_indicator hA, lintegral_const, Measure.restrict_apply_univ]
  exact le_of_eq (by ring)

private lemma product_gaussian_rectangle_bound {v : NNReal} (hv : v ≠ 0)
    (e a b ε : ℝ) (he : |e| ≤ 1 / 2) (hε : 0 ≤ ε) :
    ((gaussianReal 0 v).prod (gaussianReal 0 (Real.toNNReal ((v : ℝ) * (1 - e ^ 2)))))
      {p : ℝ × ℝ | p.1 ∈ Set.Icc (a - ε) (a + ε) ∧ e * p.1 + p.2 ∈ Set.Icc (b - ε) (b + ε)} ≤
      ENNReal.ofReal (Real.exp (e ^ 2 + e * a * b / ((v : ℝ) * (1 - e ^ 2)) +
        (2 * ε / (v : ℝ)) * (|a| + |b| + ε))) *
        (gaussianReal 0 v (Set.Icc (a - ε) (a + ε)) * gaussianReal 0 v (Set.Icc (b - ε) (b + ε))) := by
  apply product_slice_bound _ _ measurableSet_Icc measurableSet_Icc
  intro s hs
  have hs' : |s - a| ≤ ε := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h := conditional_gaussian_interval_bound hv e a b s ε he hε hs'
  have hl : HasLaw (fun t : ℝ => e * s + t)
      (gaussianReal (e * s) (Real.toNNReal ((v : ℝ) * (1 - e ^ 2))))
      (gaussianReal 0 (Real.toNNReal ((v : ℝ) * (1 - e ^ 2)))) := by
    simpa only [zero_add, id_eq] using gaussianReal_const_add
      (HasLaw.id (μ := gaussianReal 0 (Real.toNNReal ((v : ℝ) * (1 - e ^ 2))))) (e * s)
  rw [hl.measure_eq (p := fun t => t ∈ Set.Icc (b - ε) (b + ε)) measurableSet_Icc]
  have hh := ENNReal.ofReal_le_ofReal h
  simpa only [ENNReal.ofReal_mul (Real.exp_pos _).le, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _), Set.ofPred_mem_eq] using hh

private noncomputable def coloringCorrelation {n : ℕ} (x y : Fin n → Bool) : ℝ :=
  (∑ i, signedValue x i * signedValue y i) / (n : ℝ)

private lemma signed_sum_sq {n : ℕ} (x : Fin n → Bool) : ∑ i, signedValue x i ^ 2 = (n : ℝ) := by
  simp only [signedValue_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

private lemma correlation_mul_n {n : ℕ} (hn : 0 < n) (x y : Fin n → Bool) :
    coloringCorrelation x y * (n : ℝ) = ∑ i, signedValue x i * signedValue y i := by
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))

private lemma signed_pair_residual_orthogonal {n : ℕ} (hn : 0 < n) (x y : Fin n → Bool) :
    ∑ i, signedValue x i * (signedValue y i - coloringCorrelation x y * signedValue x i) = 0 := by
  have he (i : Fin n) : signedValue x i * (signedValue y i - coloringCorrelation x y * signedValue x i) =
      signedValue x i * signedValue y i - coloringCorrelation x y * signedValue x i ^ 2 := by ring
  simp_rw [he, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [signed_sum_sq, correlation_mul_n hn, sub_self]

private lemma signed_pair_residual_norm {n : ℕ} (hn : 0 < n) (x y : Fin n → Bool) :
    ∑ i, (signedValue y i - coloringCorrelation x y * signedValue x i) ^ 2 =
      (n : ℝ) * (1 - coloringCorrelation x y ^ 2) := by
  have he (i : Fin n) : (signedValue y i - coloringCorrelation x y * signedValue x i) ^ 2 =
      signedValue y i ^ 2 - 2 * coloringCorrelation x y * (signedValue x i * signedValue y i) +
        coloringCorrelation x y ^ 2 * signedValue x i ^ 2 := by ring
  simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, signed_sum_sq]
  have hh := correlation_mul_n hn x y
  rw [← hh]
  ring

private lemma gaussianRow_coloring_law {n : ℕ} (v : NNReal) (x : Fin n → Bool) :
    HasLaw (fun r : Fin n → ℝ => ∑ i, signedValue x i * r i)
      (gaussianReal 0 (Real.toNNReal ((v : ℝ) * (n : ℝ)))) (gaussianRowLaw n v) := by
  simpa only [signed_sum_sq] using gaussianRow_linear_law v (signedValue x)

private lemma gaussianRow_coloring_pair_decompose {n : ℕ} (hn : 0 < n) (v : NNReal) (x y : Fin n → Bool) :
    HasLaw (fun r : Fin n → ℝ =>
      (∑ i, signedValue x i * r i,
        ∑ i, (signedValue y i - coloringCorrelation x y * signedValue x i) * r i))
      ((gaussianReal 0 (Real.toNNReal ((v : ℝ) * (n : ℝ)))).prod
        (gaussianReal 0 (Real.toNNReal ((v : ℝ) * (n : ℝ) * (1 - coloringCorrelation x y ^ 2)))))
      (gaussianRowLaw n v) := by
  have h := gaussianRow_orthogonal_pair_law v (signedValue x)
    (fun i => signedValue y i - coloringCorrelation x y * signedValue x i)
    (signed_pair_residual_orthogonal hn x y)
  simpa only [signed_sum_sq, signed_pair_residual_norm hn, mul_assoc] using h

private lemma gaussianRow_coloring_rectangle_bound {n : ℕ} (hn : 0 < n) {v : NNReal} (hv : v ≠ 0)
    (x y : Fin n → Bool) (he : |coloringCorrelation x y| ≤ 1 / 2) (a b ε : ℝ) (hε : 0 ≤ ε) :
    (gaussianRowLaw n v).real {r | (∑ i, signedValue x i * r i) ∈ Set.Icc (a - ε) (a + ε) ∧
      (∑ i, signedValue y i * r i) ∈ Set.Icc (b - ε) (b + ε)} ≤
      Real.exp (coloringCorrelation x y ^ 2 +
        coloringCorrelation x y * a * b / ((v : ℝ) * (n : ℝ) * (1 - coloringCorrelation x y ^ 2)) +
        (2 * ε / ((v : ℝ) * (n : ℝ))) * (|a| + |b| + ε)) *
      (gaussianReal 0 (Real.toNNReal ((v : ℝ) * (n : ℝ)))).real (Set.Icc (a - ε) (a + ε)) *
      (gaussianReal 0 (Real.toNNReal ((v : ℝ) * (n : ℝ)))).real (Set.Icc (b - ε) (b + ε)) := by
  let e := coloringCorrelation x y
  let V := Real.toNNReal ((v : ℝ) * (n : ℝ))
  have hv0 : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hV0 : 0 < (v : ℝ) * (n : ℝ) := mul_pos hv0 (Nat.cast_pos.mpr hn)
  have hV : V ≠ 0 := (Real.toNNReal_pos.mpr hV0).ne'
  have hVr : (V : ℝ) = (v : ℝ) * (n : ℝ) := Real.coe_toNNReal _ hV0.le
  have h := product_gaussian_rectangle_bound hV e a b ε he hε
  rw [hVr] at h
  have hl := gaussianRow_coloring_pair_decompose hn v x y
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Set.Icc (a - ε) (a + ε) ∧
      e * p.1 + p.2 ∈ Set.Icc (b - ε) (b + ε)} :=
    (measurableSet_Icc.preimage measurable_fst).inter (measurableSet_Icc.preimage (by fun_prop))
  have hlm := hl.measure_eq hm
  have hy (r : Fin n → ℝ) : coloringCorrelation x y * (∑ i, signedValue x i * r i) +
      (∑ i, (signedValue y i - coloringCorrelation x y * signedValue x i) * r i) =
        ∑ i, signedValue y i * r i := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  dsimp only [e] at hlm
  simp only [hy] at hlm
  rw [← hlm] at h
  have hh := ENNReal.toReal_mono (by finiteness) h
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    measureReal_def, mul_assoc] using hh

private noncomputable def matrixEntryLaw (d n : ℕ) (v : NNReal) : Measure (Fin d → Fin n → ℝ) :=
  Measure.pi (fun _ => gaussianRowLaw n v)

private instance matrixEntryLaw_probability (d n : ℕ) (v : NNReal) : IsProbabilityMeasure (matrixEntryLaw d n v) := by
  unfold matrixEntryLaw
  infer_instance

private def fixedColoringEvent {d n : ℕ} (M : Fin d → Fin n → ℝ) (ε : ℝ) (x : Fin n → Bool) :
    Set (Fin d → Fin n → ℝ) :=
  {R | ∀ i, |matrixColoring M x i + ∑ j, signedValue x j * R i j| ≤ ε}

private lemma fixedColoringEvent_measurable {d n : ℕ} (M : Fin d → Fin n → ℝ) (ε : ℝ) (x : Fin n → Bool) :
    MeasurableSet (fixedColoringEvent M ε x) := by
  unfold fixedColoringEvent
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  exact measurableSet_le (by fun_prop) measurable_const

private noncomputable def coloringProbability {d n : ℕ} (M : Fin d → Fin n → ℝ) (v : NNReal) (ε : ℝ)
    (x : Fin n → Bool) : ℝ := (matrixEntryLaw d n v).real (fixedColoringEvent M ε x)

private noncomputable def pairProbability {d n : ℕ} (M : Fin d → Fin n → ℝ) (v : NNReal) (ε : ℝ)
    (x y : Fin n → Bool) : ℝ :=
  (matrixEntryLaw d n v).real (fixedColoringEvent M ε x ∩ fixedColoringEvent M ε y)

private lemma coloringProbability_nonneg {d n : ℕ} (M : Fin d → Fin n → ℝ) (v : NNReal) (ε : ℝ)
    (x : Fin n → Bool) : 0 ≤ coloringProbability M v ε x := measureReal_nonneg

private lemma pairProbability_le_left {d n : ℕ} (M : Fin d → Fin n → ℝ) (v : NNReal) (ε : ℝ)
    (x y : Fin n → Bool) : pairProbability M v ε x y ≤ coloringProbability M v ε x :=
  measureReal_mono Set.inter_subset_left

private lemma coloringProbability_product {d n : ℕ} (M : Fin d → Fin n → ℝ) (v : NNReal) (ε : ℝ)
    (x : Fin n → Bool) :
    coloringProbability M v ε x =
      ∏ i : Fin d, (gaussianReal 0 (Real.toNNReal ((v : ℝ) * (n : ℝ)))).real
        (Set.Icc (-matrixColoring M x i - ε) (-matrixColoring M x i + ε)) := by
  have hset : fixedColoringEvent M ε x = Set.univ.pi (fun i =>
      {r : Fin n → ℝ | (∑ j, signedValue x j * r j) ∈
        Set.Icc (-matrixColoring M x i - ε) (-matrixColoring M x i + ε)}) := by
    ext R
    simp only [fixedColoringEvent, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc, abs_le]
    apply forall_congr'
    intro i
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  unfold coloringProbability matrixEntryLaw
  rw [hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i hi
  have hl := gaussianRow_coloring_law v x
  rw [hl.measure_eq (p := fun t => t ∈
    Set.Icc (-matrixColoring M x i - ε) (-matrixColoring M x i + ε)) measurableSet_Icc]
  rfl

private lemma pairProbability_product {d n : ℕ} (M : Fin d → Fin n → ℝ) (v : NNReal) (ε : ℝ)
    (x y : Fin n → Bool) :
    pairProbability M v ε x y =
      ∏ i : Fin d, (gaussianRowLaw n v).real
        {r | (∑ j, signedValue x j * r j) ∈ Set.Icc (-matrixColoring M x i - ε) (-matrixColoring M x i + ε) ∧
          (∑ j, signedValue y j * r j) ∈ Set.Icc (-matrixColoring M y i - ε) (-matrixColoring M y i + ε)} := by
  have hset : fixedColoringEvent M ε x ∩ fixedColoringEvent M ε y = Set.univ.pi (fun i =>
      {r : Fin n → ℝ | (∑ j, signedValue x j * r j) ∈
        Set.Icc (-matrixColoring M x i - ε) (-matrixColoring M x i + ε) ∧
        (∑ j, signedValue y j * r j) ∈
        Set.Icc (-matrixColoring M y i - ε) (-matrixColoring M y i + ε)}) := by
    ext R
    simp only [fixedColoringEvent, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
      forall_true_left, Set.mem_Icc, abs_le]
    constructor
    · intro h i
      constructor <;> constructor
      all_goals linarith [(h.1 i).1, (h.1 i).2, (h.2 i).1, (h.2 i).2]
    · intro h
      constructor <;> intro i <;> constructor
      all_goals linarith [(h i).1.1, (h i).1.2, (h i).2.1, (h i).2.2]
  unfold pairProbability matrixEntryLaw
  rw [hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

private lemma pairProbability_strong {d n : ℕ} (hn : 0 < n) (M : Fin d → Fin n → ℝ)
    {v : NNReal} (hv : v ≠ 0) (ε : ℝ) (hε : 0 ≤ ε) (x y : Fin n → Bool)
    (he : |coloringCorrelation x y| ≤ 1 / 2) :
    pairProbability M v ε x y ≤ coloringProbability M v ε x * coloringProbability M v ε y *
      Real.exp ((d : ℝ) * coloringCorrelation x y ^ 2 +
        coloringCorrelation x y * (∑ i, matrixColoring M x i * matrixColoring M y i) /
          ((v : ℝ) * (n : ℝ) * (1 - coloringCorrelation x y ^ 2)) +
        (2 * ε / ((v : ℝ) * (n : ℝ))) *
          ((∑ i, |matrixColoring M x i|) + (∑ i, |matrixColoring M y i|) + (d : ℝ) * ε)) := by
  rw [pairProbability_product]
  have hbound := Finset.prod_le_prod₀
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) =>
      (measureReal_nonneg : 0 ≤ (gaussianRowLaw n v).real _))
    (fun i _ => gaussianRow_coloring_rectangle_bound hn hv x y he
      (-matrixColoring M x i) (-matrixColoring M y i) ε hε)
  apply hbound.trans_eq
  simp only [Finset.prod_mul_distrib, abs_neg, mul_neg, neg_mul, neg_neg,
    ← coloringProbability_product, ← Real.exp_sum]
  have heq : (∑ i : Fin d,
      (coloringCorrelation x y ^ 2 +
        coloringCorrelation x y * matrixColoring M x i * matrixColoring M y i /
          ((v : ℝ) * (n : ℝ) * (1 - coloringCorrelation x y ^ 2)) +
        (2 * ε / ((v : ℝ) * (n : ℝ))) * (|matrixColoring M x i| + |matrixColoring M y i| + ε))) =
      (d : ℝ) * coloringCorrelation x y ^ 2 +
        coloringCorrelation x y * (∑ i, matrixColoring M x i * matrixColoring M y i) /
          ((v : ℝ) * (n : ℝ) * (1 - coloringCorrelation x y ^ 2)) +
        (2 * ε / ((v : ℝ) * (n : ℝ))) *
          ((∑ i, |matrixColoring M x i|) + (∑ i, |matrixColoring M y i|) + (d : ℝ) * ε) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_div, mul_assoc, ← Finset.mul_sum]
  rw [heq]
  ring

private lemma sum_abs_le_eight_d {d : ℕ} (a : Fin d → ℝ) (ha : ∑ i, a i ^ 2 ≤ 64 * (d : ℝ)) :
    ∑ i, |a i| ≤ 8 * (d : ℝ) := by
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |a i|) (fun _ => (1 : ℝ))
  simp only [mul_one, sq_abs, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hs
  have hsq : (∑ i, |a i|) ^ 2 ≤ (8 * (d : ℝ)) ^ 2 := by
    have h := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg d)
    nlinarith
  exact le_of_sq_le_sq hsq (by positivity)

private noncomputable def smallTolerance (d : ℕ) (V : ℝ) : ℝ := min 1 V / (d : ℝ) ^ 2

private lemma smallTolerance_pos {d : ℕ} (hd : 0 < d) {V : ℝ} (hV : 0 < V) :
    0 < smallTolerance d V := by
  unfold smallTolerance
  exact div_pos (lt_min zero_lt_one hV) (sq_pos_of_pos (Nat.cast_pos.mpr hd))

private lemma smallTolerance_le_one {d : ℕ} (hd : 0 < d) {V : ℝ} :
    smallTolerance d V ≤ 1 := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  unfold smallTolerance
  rw [div_le_one (sq_pos_of_pos (Nat.cast_pos.mpr hd))]
  exact (min_le_left _ _).trans (by nlinarith)

private lemma smallTolerance_error {d : ℕ} (hd : 0 < d) {V : ℝ} (hV : 0 < V) :
    smallTolerance d V * (d : ℝ) / V ≤ 1 / (d : ℝ) := by
  have hd0 : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  unfold smallTolerance
  have hm := min_le_right (1 : ℝ) V
  rw [div_le_div_iff₀ hV hd0]
  field_simp
  nlinarith

private lemma smallTolerance_le_inverse {d : ℕ} (hd : 0 < d) {V : ℝ} :
    smallTolerance d V ≤ (d : ℝ)⁻¹ := by
  have hd0 : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  unfold smallTolerance
  rw [div_le_iff₀ (sq_pos_of_pos hd0)]
  have he : (d : ℝ)⁻¹ * (d : ℝ) ^ 2 = d := by field_simp
  rw [he]
  exact (min_le_left _ _).trans hd1

private lemma coarse_density_prefactor (V : ℝ) (hV : 0 < V) :
    1 / (V + 1) ≤ 2 * (Real.sqrt (2 * Real.pi * V))⁻¹ := by
  have hs0 : 0 < Real.sqrt (2 * Real.pi * V) := Real.sqrt_pos.mpr (by positivity)
  have hsum : 0 < V + 1 := by linarith
  have hpi : Real.pi ≤ 4 := Real.pi_le_four
  have hs : Real.sqrt (2 * Real.pi * V) ≤ 2 * (V + 1) := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [sq_nonneg V, mul_nonneg (sub_nonneg.mpr hpi) hV.le]
  rw [← div_eq_mul_inv, div_le_div_iff₀ hsum hs0]
  simpa only [one_mul] using hs

private lemma coloringProbability_lower_coarse {d n : ℕ} (M : Fin d → Fin n → ℝ)
    {v : NNReal} (hv : v ≠ 0) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (x : Fin n → Bool) (hx : ∑ i, matrixColoring M x i ^ 2 ≤ 64 * (d : ℝ)) :
    (ε / ((v : ℝ) * (n : ℝ) + 1)) ^ d *
      Real.exp (-41 * (d : ℝ) / ((v : ℝ) * (n : ℝ))) ≤ coloringProbability M v ε x := by
  let V : ℝ := (v : ℝ) * (n : ℝ)
  have hV : 0 < V := mul_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)) (Nat.cast_pos.mpr hn)
  have hVnn : Real.toNNReal V ≠ 0 := (Real.toNNReal_pos.mpr hV).ne'
  have hnorm := sum_abs_le_eight_d (matrixColoring M x) hx
  have hprod := Finset.prod_le_prod₀
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) =>
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hε.le)
        (gaussianPDFReal_nonneg 0 (Real.toNNReal V) (-matrixColoring M x i))) (Real.exp_pos _).le)
    (fun i _ => (gaussianReal_interval_bounds hVnn (-matrixColoring M x i) ε hε).1)
  rw [← coloringProbability_product M v ε x] at hprod
  apply le_trans (b := (∏ i : Fin d,
    2 * ε * gaussianPDFReal 0 (Real.toNNReal V) (-matrixColoring M x i) *
      Real.exp (-(ε * (2 * |-matrixColoring M x i| + ε) / (2 * (Real.toNNReal V : ℝ)))))) ?_ hprod
  have heq : (∏ i : Fin d,
      2 * ε * gaussianPDFReal 0 (Real.toNNReal V) (-matrixColoring M x i) *
        Real.exp (-(ε * (2 * |-matrixColoring M x i| + ε) / (2 * (Real.toNNReal V : ℝ))))) =
      (2 * ε * (Real.sqrt (2 * Real.pi * V))⁻¹) ^ d *
        Real.exp (-((∑ i, matrixColoring M x i ^ 2) +
          ε * (2 * (∑ i, |matrixColoring M x i|) + (d : ℝ) * ε)) / (2 * V)) := by
    unfold gaussianPDFReal
    rw [Real.coe_toNNReal _ hV.le]
    simp only [sub_zero, neg_sq, abs_neg]
    have he (i : Fin d) : 2 * ε * ((Real.sqrt (2 * Real.pi * V))⁻¹ *
        Real.exp (-(matrixColoring M x i ^ 2) / (2 * V))) *
        Real.exp (-(ε * (2 * |matrixColoring M x i| + ε) / (2 * V))) =
        (2 * ε * (Real.sqrt (2 * Real.pi * V))⁻¹) *
        Real.exp (-(matrixColoring M x i ^ 2 + ε * (2 * |matrixColoring M x i| + ε)) / (2 * V)) := by
      have he : -(matrixColoring M x i ^ 2 + ε * (2 * |matrixColoring M x i| + ε)) / (2 * V) =
          -(matrixColoring M x i ^ 2) / (2 * V) - ε * (2 * |matrixColoring M x i| + ε) / (2 * V) := by ring
      rw [he, sub_eq_add_neg, Real.exp_add]
      ring
    simp_rw [he, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum]
    rw [mul_pow, mul_pow]
    congr 1
    congr 1
    simp only [← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [heq]
  apply mul_le_mul
  · apply pow_le_pow_left₀ (div_nonneg hε.le (by positivity))
    have h := mul_le_mul_of_nonneg_left (coarse_density_prefactor V hV) hε.le
    simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, one_mul, V] using h
  · apply Real.exp_le_exp.mpr
    have hsq : ε ^ 2 ≤ 1 := by nlinarith
    have hεd : ε * (2 * (∑ i, |matrixColoring M x i|) + (d : ℝ) * ε) ≤ 17 * (d : ℝ) := by
      have ht : 2 * (∑ i, |matrixColoring M x i|) + (d : ℝ) * ε ≤ 17 * (d : ℝ) := by
        have hh := mul_le_mul_of_nonneg_left hε1 (Nat.cast_nonneg d)
        nlinarith
      have ht0 : 0 ≤ 2 * (∑ i, |matrixColoring M x i|) + (d : ℝ) * ε := by positivity
      exact (mul_le_mul_of_nonneg_left ht hε.le).trans
        (mul_le_of_le_one_left (by positivity) hε1)
    change -41 * (d : ℝ) / V ≤ _
    rw [div_le_div_iff₀ hV (by positivity : 0 < 2 * V)]
    nlinarith
  · exact (Real.exp_pos _).le
  · positivity

private lemma pairProbability_strong_bounded {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (M : Fin d → Fin n → ℝ) {v : NNReal} (hv : v ≠ 0) (x y : Fin n → Bool)
    (hx : ∑ i, matrixColoring M x i ^ 2 ≤ 64 * (d : ℝ))
    (hy : ∑ i, matrixColoring M y i ^ 2 ≤ 64 * (d : ℝ))
    (he : |coloringCorrelation x y| ≤ 1 / 2) :
    pairProbability M v (smallTolerance d ((v : ℝ) * (n : ℝ))) x y ≤
      coloringProbability M v (smallTolerance d ((v : ℝ) * (n : ℝ))) x *
      coloringProbability M v (smallTolerance d ((v : ℝ) * (n : ℝ))) y *
      Real.exp (34 / (d : ℝ) + (d : ℝ) * coloringCorrelation x y ^ 2 +
        2 * |coloringCorrelation x y| * |∑ i, matrixColoring M x i * matrixColoring M y i| /
          ((v : ℝ) * (n : ℝ))) := by
  let V := (v : ℝ) * (n : ℝ)
  let ε := smallTolerance d V
  have hV : 0 < V := mul_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)) (Nat.cast_pos.mpr hn)
  have hε : 0 < ε := smallTolerance_pos hd hV
  have hε1 : ε ≤ 1 := smallTolerance_le_one hd
  have he2 : coloringCorrelation x y ^ 2 ≤ 1 / 4 := by
    have h := (sq_le_sq₀ (abs_nonneg _) (show (0 : ℝ) ≤ 1 / 2 by positivity)).mpr he
    norm_num at h
    exact h
  have hq : 0 < 1 - coloringCorrelation x y ^ 2 := by linarith
  have hnormx := sum_abs_le_eight_d (matrixColoring M x) hx
  have hnormy := sum_abs_le_eight_d (matrixColoring M y) hy
  have herr : (2 * ε / V) *
      ((∑ i, |matrixColoring M x i|) + (∑ i, |matrixColoring M y i|) + (d : ℝ) * ε) ≤
        34 / (d : ℝ) := by
    have hsum : (∑ i, |matrixColoring M x i|) + (∑ i, |matrixColoring M y i|) + (d : ℝ) * ε ≤
        17 * (d : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hε1 (Nat.cast_nonneg d)
      linarith
    have h := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2 * ε / V by positivity)
    have he := smallTolerance_error hd hV
    change ε * (d : ℝ) / V ≤ 1 / (d : ℝ) at he
    calc
      _ ≤ 2 * ε / V * (17 * (d : ℝ)) := h
      _ = 34 * (ε * (d : ℝ) / V) := by ring
      _ ≤ 34 * (1 / (d : ℝ)) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = 34 / (d : ℝ) := by ring
  have hcross : coloringCorrelation x y * (∑ i, matrixColoring M x i * matrixColoring M y i) /
      (V * (1 - coloringCorrelation x y ^ 2)) ≤
        2 * |coloringCorrelation x y| * |∑ i, matrixColoring M x i * matrixColoring M y i| / V := by
    have hneg := le_abs_self (coloringCorrelation x y * (∑ i, matrixColoring M x i * matrixColoring M y i))
    rw [abs_mul] at hneg
    have h := div_le_div_of_nonneg_right hneg (mul_nonneg hV.le hq.le)
    apply h.trans
    rw [div_le_div_iff₀ (mul_pos hV hq) hV]
    have hp0 : 0 ≤ |coloringCorrelation x y| * |∑ i, matrixColoring M x i * matrixColoring M y i| := by positivity
    nlinarith [mul_nonneg hp0 (show 0 ≤ 1 - 2 * coloringCorrelation x y ^ 2 by linarith),
      mul_nonneg hV.le (mul_nonneg hp0 (show 0 ≤ 1 - 2 * coloringCorrelation x y ^ 2 by linarith))]
  apply (pairProbability_strong hn M hv ε hε.le x y he).trans
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (coloringProbability_nonneg _ _ _ _) (coloringProbability_nonneg _ _ _ _))
  apply Real.exp_le_exp.mpr
  change _ ≤ 34 / (d : ℝ) + (d : ℝ) * coloringCorrelation x y ^ 2 +
    2 * |coloringCorrelation x y| * |∑ i, matrixColoring M x i * matrixColoring M y i| / V
  linarith

/-! ## Second moment of the weighted success count -/

private noncomputable def weightedMass {d n : ℕ} (M : Fin d → Fin n → ℝ) (ε : ℝ)
    (w : (Fin n → Bool) → ℝ) (R : Fin d → Fin n → ℝ) : ℝ :=
  ∑ x, w x * (fixedColoringEvent M ε x).indicator (fun _ => 1) R

private lemma weightedMass_measurable {d n : ℕ} (M : Fin d → Fin n → ℝ) (ε : ℝ)
    (w : (Fin n → Bool) → ℝ) : Measurable (weightedMass M ε w) := by
  apply Finset.measurable_sum
  intro x hx
  exact measurable_const.mul (measurable_const.indicator (fixedColoringEvent_measurable M ε x))

private lemma weightedMass_nonneg {d n : ℕ} (M : Fin d → Fin n → ℝ) (ε : ℝ)
    (w : (Fin n → Bool) → ℝ) (hw : ∀ x, 0 ≤ w x) (R : Fin d → Fin n → ℝ) :
    0 ≤ weightedMass M ε w R := by
  apply Finset.sum_nonneg
  intro x hx
  apply mul_nonneg (hw x)
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

private lemma weightedMass_integral {d n : ℕ} (M : Fin d → Fin n → ℝ) (ε : ℝ)
    (w : (Fin n → Bool) → ℝ) (v : NNReal) :
    (∫ R, weightedMass M ε w R ∂matrixEntryLaw d n v) = ∑ x, w x * coloringProbability M v ε x := by
  unfold weightedMass
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro x hx
    rw [integral_const_mul, integral_indicator (fixedColoringEvent_measurable M ε x)]
    simp [coloringProbability]
  · intro x hx
    exact ((integrable_const (1 : ℝ)).indicator (fixedColoringEvent_measurable M ε x)).const_mul (w x)

private lemma weightedMass_sq_integral {d n : ℕ} (M : Fin d → Fin n → ℝ) (ε : ℝ)
    (w : (Fin n → Bool) → ℝ) (v : NNReal) :
    (∫ R, (weightedMass M ε w R) ^ 2 ∂matrixEntryLaw d n v) =
      ∑ x, ∑ y, w x * w y * pairProbability M v ε x y := by
  classical
  have he (R : Fin d → Fin n → ℝ) : (weightedMass M ε w R) ^ 2 =
      ∑ x, ∑ y, (w x * w y) * (fixedColoringEvent M ε x ∩ fixedColoringEvent M ε y).indicator
        (fun _ => 1) R := by
    unfold weightedMass
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y hy
    by_cases hRx : R ∈ fixedColoringEvent M ε x <;>
      by_cases hRy : R ∈ fixedColoringEvent M ε y <;>
      simp only [Set.indicator, Set.mem_inter_iff, hRx, hRy, and_true, and_false, ite_true, ite_false,
        mul_one, mul_zero, zero_mul]
  simp_rw [he]
  have hi (x y : Fin n → Bool) : Integrable
      (fun R => (w x * w y) * (fixedColoringEvent M ε x ∩ fixedColoringEvent M ε y).indicator
        (fun _ => (1 : ℝ)) R) (matrixEntryLaw d n v) :=
    ((integrable_const (1 : ℝ)).indicator ((fixedColoringEvent_measurable M ε x).inter
      (fixedColoringEvent_measurable M ε y))).const_mul _
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hi x y))]
  apply Finset.sum_congr rfl
  intro x hx
  rw [integral_finsetSum _ (fun y _ => hi x y)]
  apply Finset.sum_congr rfl
  intro y hy
  rw [integral_const_mul, integral_indicator ((fixedColoringEvent_measurable M ε x).inter
    (fixedColoringEvent_measurable M ε y))]
  simp [pairProbability]

private lemma finite_pair_weights_sum {α β : Type*} [Fintype α] [Fintype β]
    (w : α → ℝ) (z : β → ℝ) (hw : ∑ x, w x = 1) (hz : ∑ y, z y = 1) :
    ∑ p : α × β, w p.1 * z p.2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, hz, mul_one, hw]

private lemma finite_weighted_event_mono {α : Type*} [Fintype α]
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ x, P x → Q x) :
    (∑ x, if P x then w x else 0) ≤ ∑ x, if Q x then w x else 0 := by
  apply Finset.sum_le_sum
  intro x hx
  by_cases hp : P x
  · rw [ite_eq_left hp, ite_eq_left (h x hp)]
  · rw [ite_eq_right hp]
    split_ifs <;> first | exact hw x | exact le_rfl

private lemma finite_weighted_event_union {α : Type*} [Fintype α]
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] :
    (∑ x, if P x ∨ Q x then w x else 0) ≤
      (∑ x, if P x then w x else 0) + (∑ x, if Q x then w x else 0) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  by_cases hp : P x <;> by_cases hq : Q x <;>
    simp only [hp, hq, or_true, or_false, ite_true, ite_false, add_zero, zero_add]
  all_goals linarith [hw x]

private noncomputable def normalizedColoringInner {n : ℕ} (x y : Fin n → Bool) : ℝ :=
  |∑ i, signedValue x i * signedValue y i| / Real.sqrt (n : ℝ)

private noncomputable def normalizedDiscrepancyInner {d n : ℕ} (M : Fin d → Fin n → ℝ)
    (x y : Fin n → Bool) : ℝ :=
  |∑ i, matrixColoring M x i * matrixColoring M y i| / (8 * Real.sqrt (d : ℝ))

private lemma normalizedColoringInner_tail {n : ℕ} (hn : 0 < n)
    (w : (Fin n → Bool) → ℝ) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (htail : ∀ u : Fin n → ℝ, ∀ t : ℝ, 0 ≤ t → ∑ i, u i ^ 2 ≤ 1 →
      (∑ x, if t ≤ |∑ i, u i * signedValue x i| then w x else 0) ≤ 4 * Real.exp (-(t ^ 2) / 16))
    (t : ℝ) (ht : 0 ≤ t) :
    (∑ p : (Fin n → Bool) × (Fin n → Bool),
      if t ≤ normalizedColoringInner p.1 p.2 then w p.1 * w p.2 else 0) ≤
      4 * Real.exp (-(t ^ 2) / 16) := by
  have hn0 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hs (y : Fin n → Bool) : ∑ i, (signedValue y i / Real.sqrt (n : ℝ)) ^ 2 ≤ 1 := by
    simp only [div_pow, Real.sq_sqrt (Nat.cast_nonneg n), ← Finset.sum_div, signed_sum_sq,
      div_self (show (n : ℝ) ≠ 0 from (Nat.cast_pos.mpr hn).ne'), le_refl]
  have hid (x y : Fin n → Bool) : normalizedColoringInner x y =
      |∑ i, (signedValue y i / Real.sqrt (n : ℝ)) * signedValue x i| := by
    simp only [normalizedColoringInner, div_mul_eq_mul_div, ← Finset.sum_div, abs_div,
      abs_of_pos hn0]
    congr 2
    apply Finset.sum_congr rfl
    intro i hi
    exact mul_comm _ _
  simp_rw [hid]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  calc
    _ = ∑ y, w y * (∑ x, if t ≤ |∑ i, (signedValue y i / Real.sqrt (n : ℝ)) * signedValue x i|
        then w x else 0) := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      split_ifs <;> ring
    _ ≤ ∑ y, w y * (4 * Real.exp (-(t ^ 2) / 16)) := by
      apply Finset.sum_le_sum
      intro y hy
      exact mul_le_mul_of_nonneg_left (htail _ t ht (hs y)) (hw y)
    _ = _ := by rw [← Finset.sum_mul, hw1, one_mul]

private lemma normalizedDiscrepancyInner_tail {d n : ℕ} (hd : 0 < d)
    (M : Fin d → Fin n → ℝ) (w : (Fin n → Bool) → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (hnorm : ∀ x, w x ≠ 0 → ∑ i, matrixColoring M x i ^ 2 ≤ 64 * (d : ℝ))
    (htail : ∀ u : Fin d → ℝ, ∀ t : ℝ, 0 ≤ t → ∑ i, u i ^ 2 ≤ 1 →
      (∑ x, if t ≤ |∑ i, u i * matrixColoring M x i| then w x else 0) ≤
        4 * Real.exp (-(t ^ 2) / 16))
    (t : ℝ) (ht : 0 ≤ t) :
    (∑ p : (Fin n → Bool) × (Fin n → Bool),
      if t ≤ normalizedDiscrepancyInner M p.1 p.2 then w p.1 * w p.2 else 0) ≤
      4 * Real.exp (-(t ^ 2) / 16) := by
  have hd0 : 0 < 8 * Real.sqrt (d : ℝ) := mul_pos (by positivity) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))
  have hs (y : Fin n → Bool) (hy : w y ≠ 0) :
      ∑ i, (matrixColoring M y i / (8 * Real.sqrt (d : ℝ))) ^ 2 ≤ 1 := by
    simp only [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), ← Finset.sum_div]
    rw [div_le_one (by positivity : 0 < (8 : ℝ) ^ 2 * (d : ℝ))]
    norm_num
    exact hnorm y hy
  have hid (x y : Fin n → Bool) : normalizedDiscrepancyInner M x y =
      |∑ i, (matrixColoring M y i / (8 * Real.sqrt (d : ℝ))) * matrixColoring M x i| := by
    simp only [normalizedDiscrepancyInner, div_mul_eq_mul_div, ← Finset.sum_div, abs_div,
      abs_of_pos hd0]
    congr 2
    apply Finset.sum_congr rfl
    intro i hi
    exact mul_comm _ _
  simp_rw [hid]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  calc
    _ = ∑ y, w y * (∑ x, if t ≤ |∑ i, (matrixColoring M y i / (8 * Real.sqrt (d : ℝ))) *
        matrixColoring M x i| then w x else 0) := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      split_ifs <;> ring
    _ ≤ ∑ y, w y * (4 * Real.exp (-(t ^ 2) / 16)) := by
      apply Finset.sum_le_sum
      intro y hy
      by_cases hwy : w y = 0
      · simp only [hwy, zero_mul, le_refl]
      · exact mul_le_mul_of_nonneg_left (htail _ t ht (hs y hwy)) (hw y)
    _ = _ := by rw [← Finset.sum_mul, hw1, one_mul]

private lemma normalized_total_tail {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (M : Fin d → Fin n → ℝ) (w : (Fin n → Bool) → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (hnorm : ∀ x, w x ≠ 0 → ∑ i, matrixColoring M x i ^ 2 ≤ 64 * (d : ℝ))
    (htailx : ∀ u : Fin n → ℝ, ∀ t : ℝ, 0 ≤ t → ∑ i, u i ^ 2 ≤ 1 →
      (∑ x, if t ≤ |∑ i, u i * signedValue x i| then w x else 0) ≤ 4 * Real.exp (-(t ^ 2) / 16))
    (htailM : ∀ u : Fin d → ℝ, ∀ t : ℝ, 0 ≤ t → ∑ i, u i ^ 2 ≤ 1 →
      (∑ x, if t ≤ |∑ i, u i * matrixColoring M x i| then w x else 0) ≤ 4 * Real.exp (-(t ^ 2) / 16))
    (t : ℝ) (ht : 0 ≤ t) :
    (∑ p : (Fin n → Bool) × (Fin n → Bool),
      if t ≤ normalizedColoringInner p.1 p.2 + normalizedDiscrepancyInner M p.1 p.2
      then w p.1 * w p.2 else 0) ≤ 8 * Real.exp (-(t ^ 2) / 64) := by
  classical
  let q : ((Fin n → Bool) × (Fin n → Bool)) → ℝ := fun p => w p.1 * w p.2
  have hq : ∀ p, 0 ≤ q p := fun p => mul_nonneg (hw p.1) (hw p.2)
  have hm := finite_weighted_event_mono q hq
    (fun p => t ≤ normalizedColoringInner p.1 p.2 + normalizedDiscrepancyInner M p.1 p.2)
    (fun p => t / 2 ≤ normalizedColoringInner p.1 p.2 ∨ t / 2 ≤ normalizedDiscrepancyInner M p.1 p.2)
    (fun p hp => by
      by_cases h : t / 2 ≤ normalizedColoringInner p.1 p.2
      · exact Or.inl h
      · exact Or.inr (by linarith))
  have hu := finite_weighted_event_union q hq
    (fun p => t / 2 ≤ normalizedColoringInner p.1 p.2)
    (fun p => t / 2 ≤ normalizedDiscrepancyInner M p.1 p.2)
  have h1 := normalizedColoringInner_tail hn w hw hw1 htailx (t / 2) (by positivity)
  have h2 := normalizedDiscrepancyInner_tail hd M w hw hw1 hnorm htailM (t / 2) (by positivity)
  have he : -((t / 2) ^ 2) / 16 = -(t ^ 2) / 64 := by ring
  rw [he] at h1 h2
  exact (hm.trans hu).trans (by dsimp [q]; linarith)

private lemma finite_subgaussian_exp_square_bound {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (q : α → ℝ) (hq : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1)
    (X : α → ℝ) (hX : ∀ x, 0 ≤ X x) (L : ℝ) (hL : 128 < L)
    (htail : ∀ t : ℝ, 0 ≤ t → (∑ x, if t ≤ X x then q x else 0) ≤ 8 * Real.exp (-(t ^ 2) / 64)) :
    (∑ x, q x * Real.exp ((X x) ^ 2 / L)) ≤
      Real.exp ((128 * Real.log 8) / L) + 1 / (L / 128 - 1) := by
  let μ := (weightsPMF q hq hq1).toMeasure
  have ht : ∀ t : ℝ, 128 * Real.log 8 < t →
      μ {x | t ≤ (X x) ^ 2} ≤ ENNReal.ofReal (Real.exp (-t / 128)) := by
    intro t ht
    have ht0 : 0 < t := lt_of_le_of_lt
      (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))) ht
    have hsub : {x | t ≤ (X x) ^ 2} ⊆ {x | Real.sqrt t ≤ X x} := by
      intro x hx
      change t ≤ (X x) ^ 2 at hx
      exact Real.sqrt_le_iff.mpr ⟨hX x, hx⟩
    have htail' := htail (Real.sqrt t) (Real.sqrt_nonneg t)
    rw [← weightsPMF_event q hq hq1, Real.sq_sqrt ht0.le] at htail'
    have hh : μ.real {x | t ≤ (X x) ^ 2} ≤ Real.exp (-t / 128) := by
      apply (measureReal_mono hsub).trans (htail'.trans _)
      have h8 : (8 : ℝ) = Real.exp (Real.log 8) := (Real.exp_log (by norm_num)).symm
      rw [h8, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith
    have hhh := ENNReal.ofReal_le_ofReal hh
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using hhh
  have hb := exponential_tail_moment_bound μ (fun x => (X x) ^ 2) (.of_discrete)
    128 L (128 * Real.log 8) (by positivity) hL
    (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))) ht
  have hi : Integrable (fun x => Real.exp ((X x) ^ 2 / L)) μ := Integrable.of_finite
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun x => (Real.exp_pos _).le)),
    weightsPMF_integral] at hb
  have hd : 0 < L / 128 - 1 := by linarith
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (Real.exp_pos _).le (by positivity))).mp hb

private lemma normalizedColoringInner_sq {n : ℕ} (hn : 0 < n) (x y : Fin n → Bool) :
    (normalizedColoringInner x y) ^ 2 = (n : ℝ) * coloringCorrelation x y ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  unfold normalizedColoringInner coloringCorrelation
  rw [div_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg n), div_pow]
  field_simp [hn0]

private lemma normalized_product {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (M : Fin d → Fin n → ℝ) (x y : Fin n → Bool) :
    normalizedColoringInner x y * normalizedDiscrepancyInner M x y =
      (Real.sqrt (n : ℝ) / (8 * Real.sqrt (d : ℝ))) *
        (|coloringCorrelation x y| * |∑ i, matrixColoring M x i * matrixColoring M y i|) := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hns : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  have hds : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).ne'
  unfold normalizedColoringInner normalizedDiscrepancyInner coloringCorrelation
  rw [abs_div, abs_of_pos (show (0 : ℝ) < n from Nat.cast_pos.mpr hn)]
  field_simp
  rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  ring

private lemma correlation_exponent_bound {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (M : Fin d → Fin n → ℝ) (V L : ℝ) (hV : 0 < V) (hL : 0 < L)
    (h1 : (d : ℝ) * L ≤ n)
    (h2 : 8 * Real.sqrt (d : ℝ) * L ≤ V * Real.sqrt (n : ℝ))
    (x y : Fin n → Bool) :
    (d : ℝ) * coloringCorrelation x y ^ 2 +
      2 * |coloringCorrelation x y| * |∑ i, matrixColoring M x i * matrixColoring M y i| / V ≤
      (normalizedColoringInner x y + normalizedDiscrepancyInner M x y) ^ 2 / L := by
  let A := normalizedColoringInner x y
  let B := normalizedDiscrepancyInner M x y
  have hA : 0 ≤ A := div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hB : 0 ≤ B := div_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  have he := normalizedColoringInner_sq hn x y
  have hp := normalized_product hd hn M x y
  have hn0 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hd0 : 0 < 8 * Real.sqrt (d : ℝ) := mul_pos (by positivity) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))
  have hc : (d : ℝ) * coloringCorrelation x y ^ 2 * L ≤ A ^ 2 := by
    rw [he]
    have h := mul_le_mul_of_nonneg_right h1 (sq_nonneg (coloringCorrelation x y))
    nlinarith
  have hcross : (|coloringCorrelation x y| * |∑ i, matrixColoring M x i * matrixColoring M y i|) * L / V ≤ A * B := by
    rw [hp]
    have hfac : L / V ≤ Real.sqrt (n : ℝ) / (8 * Real.sqrt (d : ℝ)) := by
      rw [div_le_div_iff₀ hV hd0]
      nlinarith
    have h := mul_le_mul_of_nonneg_right hfac
      (mul_nonneg (abs_nonneg (coloringCorrelation x y))
        (abs_nonneg (∑ i, matrixColoring M x i * matrixColoring M y i)))
    simpa only [div_mul_eq_mul_div, mul_comm L, mul_comm (Real.sqrt (n : ℝ) / _)] using h
  rw [le_div_iff₀ hL]
  have hh : (2 * |coloringCorrelation x y| * |∑ i, matrixColoring M x i * matrixColoring M y i| / V) * L ≤
      2 * A * B := by
    have h := mul_le_mul_of_nonneg_left hcross (show (0 : ℝ) ≤ 2 by positivity)
    convert h using 1 <;> ring
  nlinarith [sq_nonneg B]

private lemma normalized_weights_secondMoment {d n : ℕ} (M : Fin d → Fin n → ℝ) (v : NNReal) (ε : ℝ)
    (w : (Fin n → Bool) → ℝ) (hw1 : ∑ x, w x = 1)
    (hp : ∀ x, w x ≠ 0 → 0 < coloringProbability M v ε x) :
    (∫ R, weightedMass M ε (fun x => w x / coloringProbability M v ε x) R ∂matrixEntryLaw d n v) = 1 ∧
    (∫ R, (weightedMass M ε (fun x => w x / coloringProbability M v ε x) R) ^ 2 ∂matrixEntryLaw d n v) =
      ∑ x, ∑ y, w x * w y * (pairProbability M v ε x y /
        (coloringProbability M v ε x * coloringProbability M v ε y)) := by
  constructor
  · rw [weightedMass_integral, ← hw1]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hwx : w x = 0
    · simp only [hwx, zero_div, zero_mul]
    · exact div_mul_cancel₀ _ (hp x hwx).ne'
  · rw [weightedMass_sq_integral]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    ring

private lemma weightedMass_memLp_general {d n : ℕ} (M : Fin d → Fin n → ℝ) (v : NNReal) (ε : ℝ)
    (w : (Fin n → Bool) → ℝ) (hw : ∀ x, 0 ≤ w x) :
    MemLp (weightedMass M ε w) 2 (matrixEntryLaw d n v) := by
  apply memLp_of_bounded (a := 0) (b := ∑ x, w x)
  · apply ae_of_all
    intro R
    refine ⟨weightedMass_nonneg M ε w hw R, ?_⟩
    apply Finset.sum_le_sum
    intro x hx
    apply mul_le_of_le_one_right (hw x)
    exact Set.indicator_le_self' (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) R
  · exact (weightedMass_measurable M ε w).aestronglyMeasurable

private lemma fixedColoringEvent_iff {d n : ℕ} (M : Fin d → Fin n → ℝ) (ε : ℝ)
    (x : Fin n → Bool) (R : Fin d → Fin n → ℝ) :
    R ∈ fixedColoringEvent M ε x ↔
      ∀ i, |∑ j, (if x j then (1 : ℝ) else -1) * (M i j + R i j)| ≤ ε := by
  simp only [fixedColoringEvent, Set.mem_ofPred_eq, matrixColoring, signedValue,
    mul_add, Finset.sum_add_distrib]

private lemma weightedMass_pos_discrepancy {d n : ℕ}
    (M : Matrix (Fin d) (Fin n) ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (w : (Fin n → Bool) → ℝ) (R : Fin d → Fin n → ℝ) (h : 0 < weightedMass M ε w R) :
    discrepancy (M + Matrix.of R) ≤ ENNReal.ofReal ε := by
  classical
  have hex : ∃ x, R ∈ fixedColoringEvent M ε x := by
    by_contra! hnot
    have hzero : weightedMass M ε w R = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      rw [Set.indicator_of_notMem (hnot x), mul_zero]
    exact h.ne' hzero
  obtain ⟨x, hx⟩ := hex
  have hrow := (fixedColoringEvent_iff M ε x R).mp hx
  apply (discrepancy_le_signing _ (fun j => if x j then 1 else 0)).trans
  apply ENNReal.ofReal_le_ofReal
  refine (pi_norm_le_iff_of_nonneg hε).2 fun i => ?_
  have hs (j : Fin n) : signValue (if x j then (1 : Fin 2) else 0) =
      if x j then (1 : ℝ) else -1 := by
    cases x j <;> rfl
  change ‖∑ j, (M i j + R i j) * signValue (if x j then 1 else 0)‖ ≤ ε
  simpa only [hs, Real.norm_eq_abs, mul_comm] using hrow i

private lemma normalized_weights_failure_bound {d n : ℕ}
    (M : Matrix (Fin d) (Fin n) ℝ) (v : NNReal) (ε : ℝ) (hε : 0 ≤ ε)
    (w : (Fin n → Bool) → ℝ) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (hp : ∀ x, w x ≠ 0 → 0 < coloringProbability M v ε x) :
    matrixEntryLaw d n v {R | ¬ discrepancy (M + Matrix.of R) ≤ ENNReal.ofReal ε} ≤
      ENNReal.ofReal ((∑ x, ∑ y, w x * w y * (pairProbability M v ε x y /
        (coloringProbability M v ε x * coloringProbability M v ε y))) - 1) := by
  let u := fun x => w x / coloringProbability M v ε x
  have hu : ∀ x, 0 ≤ u x := fun x => div_nonneg (hw x) (coloringProbability_nonneg M v ε x)
  have h1 := (normalized_weights_secondMoment M v ε w hw1 hp).1
  have h2 := (normalized_weights_secondMoment M v ε w hw1 hp).2
  have h := secondMoment_failure_bound (matrixEntryLaw d n v) (weightedMass M ε u)
    (weightedMass_memLp_general M v ε u hu) (weightedMass_nonneg M ε u hu) (by rw [h1]; exact zero_lt_one)
  rw [h1, h2, one_pow, div_one] at h
  apply le_trans (b := matrixEntryLaw d n v {R | ¬ 0 < weightedMass M ε u R}) _ h
  apply measure_mono
  intro R hR hpos
  exact hR (weightedMass_pos_discrepancy M ε hε u R hpos)

private lemma pair_correlation_bad_tail {n : ℕ} (hn : 0 < n)
    (w : (Fin n → Bool) → ℝ) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (htail : ∀ u : Fin n → ℝ, ∀ t : ℝ, 0 ≤ t → ∑ i, u i ^ 2 ≤ 1 →
      (∑ x, if t ≤ |∑ i, u i * signedValue x i| then w x else 0) ≤ 4 * Real.exp (-(t ^ 2) / 16)) :
    (∑ p : (Fin n → Bool) × (Fin n → Bool),
      if 1 / 2 < |coloringCorrelation p.1 p.2| then w p.1 * w p.2 else 0) ≤
      4 * Real.exp (-(n : ℝ) / 64) := by
  have hm := finite_weighted_event_mono (fun p : (Fin n → Bool) × (Fin n → Bool) => w p.1 * w p.2)
    (fun p => mul_nonneg (hw p.1) (hw p.2))
    (fun p => 1 / 2 < |coloringCorrelation p.1 p.2|)
    (fun p => Real.sqrt (n : ℝ) / 2 ≤ normalizedColoringInner p.1 p.2)
    (by
      intro p hp
      have he := normalizedColoringInner_sq hn p.1 p.2
      have hn0 : 0 ≤ normalizedColoringInner p.1 p.2 :=
        div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
      apply le_of_sq_le_sq _ hn0
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n), he]
      have hs : 1 / 4 ≤ coloringCorrelation p.1 p.2 ^ 2 := by
        have h := (sq_le_sq₀ (show (0 : ℝ) ≤ 1 / 2 by positivity) (abs_nonneg _)).mpr hp.le
        norm_num at h
        exact h
      have hh := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n)
      nlinarith)
  apply hm.trans
  have h := normalizedColoringInner_tail hn w hw hw1 htail (Real.sqrt (n : ℝ) / 2) (by positivity)
  have he : -((Real.sqrt (n : ℝ) / 2) ^ 2) / 16 = -(n : ℝ) / 64 := by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  rwa [he] at h

private lemma weighted_pair_ratio_bound {α : Type*} [Fintype α]
    (w p : α → ℝ) (r B : α → α → ℝ) (E : α → α → Prop) [DecidableRel E]
    (b : ℝ) (hb : 0 < b) (hw : ∀ x, 0 ≤ w x)
    (hp : ∀ x, w x ≠ 0 → b ≤ p x)
    (hr : ∀ x y, r x y ≤ p x) (hB : ∀ x y, 0 ≤ B x y)
    (hstrong : ∀ x y, w x ≠ 0 → w y ≠ 0 → ¬E x y → r x y ≤ p x * p y * B x y) :
    (∑ x, ∑ y, w x * w y * (r x y / (p x * p y))) ≤
      (∑ z : α × α, if E z.1 z.2 then w z.1 * w z.2 else 0) / b +
        ∑ z : α × α, w z.1 * w z.2 * B z.1 z.2 := by
  classical
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro y hy
  by_cases hwx : w x = 0
  · simp only [hwx, zero_mul, ite_self, zero_div, zero_add, le_refl]
  by_cases hwy : w y = 0
  · simp only [hwy, mul_zero, zero_mul, ite_self, zero_div, zero_add, le_refl]
  have hxpos : 0 < p x := hb.trans_le (hp x hwx)
  have hypos : 0 < p y := hb.trans_le (hp y hwy)
  have hww : 0 ≤ w x * w y := mul_nonneg (hw x) (hw y)
  by_cases he : E x y
  · rw [ite_eq_left he]
    have hratio : r x y / (p x * p y) ≤ 1 / b := by
      apply (div_le_div_of_nonneg_right (hr x y) (mul_nonneg hxpos.le hypos.le)).trans
      have hc : p x / (p x * p y) = 1 / p y := by field_simp
      rw [hc]
      exact one_div_le_one_div_of_le hb (hp y hwy)
    have hh := mul_le_mul_of_nonneg_left hratio hww
    have hn : 0 ≤ w x * w y * B x y := mul_nonneg hww (hB x y)
    calc
      _ ≤ w x * w y * (1 / b) := hh
      _ = w x * w y / b := by ring
      _ ≤ (w x * w y / b) + w x * w y * B x y := le_add_of_nonneg_right hn
  · rw [ite_eq_right he, zero_div, zero_add]
    have hratio : r x y / (p x * p y) ≤ B x y := by
      rw [div_le_iff₀ (mul_pos hxpos hypos)]
      simpa only [mul_comm (B x y)] using hstrong x y hwx hwy he
    exact mul_le_mul_of_nonneg_left hratio hww

private lemma finite_secondMoment_estimate {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (M : Fin d → Fin n → ℝ) {v : NNReal} (hv : v ≠ 0)
    (w : (Fin n → Bool) → ℝ) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (hnorm : ∀ x, w x ≠ 0 → ∑ i, matrixColoring M x i ^ 2 ≤ 64 * (d : ℝ))
    (htailx : ∀ u : Fin n → ℝ, ∀ t : ℝ, 0 ≤ t → ∑ i, u i ^ 2 ≤ 1 →
      (∑ x, if t ≤ |∑ i, u i * signedValue x i| then w x else 0) ≤ 4 * Real.exp (-(t ^ 2) / 16))
    (htailM : ∀ u : Fin d → ℝ, ∀ t : ℝ, 0 ≤ t → ∑ i, u i ^ 2 ≤ 1 →
      (∑ x, if t ≤ |∑ i, u i * matrixColoring M x i| then w x else 0) ≤ 4 * Real.exp (-(t ^ 2) / 16))
    (L : ℝ) (hL : 128 < L) (h1 : (d : ℝ) * L ≤ n)
    (h2 : 8 * Real.sqrt (d : ℝ) * L ≤ (v : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ)) :
    let V := (v : ℝ) * (n : ℝ)
    let ε := smallTolerance d V
    (∑ x, ∑ y, w x * w y * (pairProbability M v ε x y /
      (coloringProbability M v ε x * coloringProbability M v ε y))) ≤
      4 * Real.exp (-(n : ℝ) / 64) /
        ((ε / (V + 1)) ^ d * Real.exp (-41 * (d : ℝ) / V)) +
      Real.exp (34 / (d : ℝ)) * (Real.exp ((128 * Real.log 8) / L) + 1 / (L / 128 - 1)) := by
  classical
  dsimp only
  let V := (v : ℝ) * (n : ℝ)
  let ε := smallTolerance d V
  let b := (ε / (V + 1)) ^ d * Real.exp (-41 * (d : ℝ) / V)
  have hV : 0 < V := mul_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)) (Nat.cast_pos.mpr hn)
  have hε : 0 < ε := smallTolerance_pos hd hV
  have hb : 0 < b := mul_pos (pow_pos (div_pos hε (by positivity)) _) (Real.exp_pos _)
  let Z : (Fin n → Bool) → (Fin n → Bool) → ℝ := fun x y =>
    normalizedColoringInner x y + normalizedDiscrepancyInner M x y
  have hZ : ∀ x y, 0 ≤ Z x y := fun x y => add_nonneg
    (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
    (div_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (Real.sqrt_nonneg _)))
  let B := fun x y => Real.exp (34 / (d : ℝ) + (Z x y) ^ 2 / L)
  have hratio := weighted_pair_ratio_bound w (coloringProbability M v ε)
    (pairProbability M v ε) B (fun x y => 1 / 2 < |coloringCorrelation x y|) b hb hw
    (fun x hx => coloringProbability_lower_coarse M hv hn ε hε (smallTolerance_le_one hd) x (hnorm x hx))
    (pairProbability_le_left M v ε)
    (fun _ _ => (Real.exp_pos _).le)
    (by
      intro x y hx hy he
      have h := pairProbability_strong_bounded hd hn M hv x y (hnorm x hx) (hnorm y hy) (le_of_not_gt he)
      apply h.trans
      apply mul_le_mul_of_nonneg_left _
        (mul_nonneg (coloringProbability_nonneg _ _ _ _) (coloringProbability_nonneg _ _ _ _))
      apply Real.exp_le_exp.mpr
      have he := correlation_exponent_bound hd hn M V L hV (by linarith) h1 h2 x y
      dsimp [B, Z]
      linarith)
  apply hratio.trans
  apply add_le_add
  · exact div_le_div_of_nonneg_right (pair_correlation_bad_tail hn w hw hw1 htailx) hb.le
  · let q : ((Fin n → Bool) × (Fin n → Bool)) → ℝ := fun p => w p.1 * w p.2
    have hq : ∀ p, 0 ≤ q p := fun p => mul_nonneg (hw p.1) (hw p.2)
    have hq1 : ∑ p, q p = 1 := finite_pair_weights_sum w w hw1 hw1
    have hexp := finite_subgaussian_exp_square_bound q hq hq1 (fun p => Z p.1 p.2)
      (fun p => hZ p.1 p.2) L hL
      (fun t ht => normalized_total_tail hd hn M w hw hw1 hnorm htailx htailM t ht)
    have he : (∑ p : (Fin n → Bool) × (Fin n → Bool), w p.1 * w p.2 * B p.1 p.2) =
        Real.exp (34 / (d : ℝ)) * ∑ p, q p * Real.exp (Z p.1 p.2 ^ 2 / L) := by
      simp only [B, Real.exp_add, Finset.mul_sum, q]
      apply Finset.sum_congr rfl
      intro p hp
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le

private lemma finite_smoothed_failure {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (M : Matrix (Fin d) (Fin n) ℝ) (hM : ColumnAdmissible M)
    {v : NNReal} (hv : v ≠ 0) (L : ℝ) (hL : 128 < L) (h1 : (d : ℝ) * L ≤ n)
    (h2 : 8 * Real.sqrt (d : ℝ) * L ≤ (v : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ)) :
    let V := (v : ℝ) * (n : ℝ)
    let ε := smallTolerance d V
    matrixEntryLaw d n v {R | ¬ discrepancy (M + Matrix.of R) ≤ ENNReal.ofReal ε} ≤
      ENNReal.ofReal (4 * Real.exp (-(n : ℝ) / 64) /
        ((ε / (V + 1)) ^ d * Real.exp (-41 * (d : ℝ) / V)) +
      Real.exp (34 / (d : ℝ)) * (Real.exp ((128 * Real.log 8) / L) + 1 / (L / 128 - 1)) - 1) := by
  dsimp only
  obtain ⟨w, hw, hw1, hnorm, htailx, htailM⟩ := bounded_joint_subgaussian_weights hd M hM
  let V := (v : ℝ) * (n : ℝ)
  let ε := smallTolerance d V
  have hV : 0 < V := mul_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)) (Nat.cast_pos.mpr hn)
  have hε : 0 < ε := smallTolerance_pos hd hV
  have hp : ∀ x, w x ≠ 0 → 0 < coloringProbability M v ε x := by
    intro x hx
    apply (mul_pos (pow_pos (div_pos hε (by positivity : 0 < V + 1)) _) (Real.exp_pos _)).trans_le
      (coloringProbability_lower_coarse M hv hn ε hε (smallTolerance_le_one hd) x (hnorm x hx))
  apply (normalized_weights_failure_bound M v ε hε.le w hw hw1 hp).trans
  apply ENNReal.ofReal_le_ofReal
  exact sub_le_sub_right
    (finite_secondMoment_estimate hd hn M hv w hw hw1 hnorm htailx htailM L hL h1 h2) 1

/-! ## The asymptotic failure bound -/

private lemma noise_power_le {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    0 < σ ^ (4 / 3 : ℝ) ∧ σ ^ (4 / 3 : ℝ) ≤ σ ∧ σ ^ (4 / 3 : ℝ) ≤ 1 := by
  refine ⟨Real.rpow_pos_of_pos hσ _, ?_, Real.rpow_le_one hσ.le hσ1 (by norm_num)⟩
  have h := Real.rpow_le_rpow_of_exponent_ge hσ hσ1 (show (1 : ℝ) ≤ 4 / 3 by norm_num)
  simpa only [Real.rpow_one] using h

private lemma noise_power_cube {σ : ℝ} (hσ : 0 < σ) :
    (σ ^ (4 / 3 : ℝ)) ^ 3 = σ ^ 4 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hσ.le]
  norm_num

private lemma dimension_ratio_properties {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hq : 1 ≤ ((n : ℝ) / (d : ℝ)) * σ ^ (4 / 3 : ℝ)) :
    let m := (n : ℝ) / (d : ℝ)
    let q := m * σ ^ (4 / 3 : ℝ)
    let V := σ ^ 2 * m
    1 ≤ m ∧ q ≤ m ∧ V ≤ m ∧ q ^ 2 ≤ m * V ∧
      (d : ℝ) * (q / 8) ≤ n ∧
      8 * Real.sqrt (d : ℝ) * (q / 8) ≤ V * Real.sqrt (n : ℝ) := by
  dsimp only
  let m := (n : ℝ) / (d : ℝ)
  let p := σ ^ (4 / 3 : ℝ)
  have hd0 : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm0 : 0 < m := div_pos hn0 hd0
  obtain ⟨hp0, hpσ, hp1⟩ := noise_power_le hσ hσ1
  have hqle : m * p ≤ m := mul_le_of_le_one_right hm0.le hp1
  have hm1 : 1 ≤ m := hq.trans hqle
  have hσ2 : σ ^ 2 ≤ 1 := by nlinarith
  have hVp : σ ^ 2 * m ≤ m := mul_le_of_le_one_left hm0.le hσ2
  have hqσ : m * p ≤ m * σ := mul_le_mul_of_nonneg_left hpσ hm0.le
  have hq2 : (m * p) ^ 2 ≤ m * (σ ^ 2 * m) := by
    have h := (sq_le_sq₀ (mul_nonneg hm0.le hp0.le) (mul_nonneg hm0.le hσ.le)).mpr hqσ
    nlinarith
  have hmd : m * (d : ℝ) = n := div_mul_cancel₀ _ hd0.ne'
  refine ⟨hm1, hqle, hVp, hq2, ?_, ?_⟩
  · change (d : ℝ) * (m * p / 8) ≤ n
    have h := mul_le_mul_of_nonneg_left hqle hd0.le
    nlinarith
  · change 8 * Real.sqrt (d : ℝ) * (m * p / 8) ≤ (σ ^ 2 * m) * Real.sqrt (n : ℝ)
    have hp3 : p ^ 3 = σ ^ 4 := noise_power_cube hσ
    have hqnonneg : 0 ≤ m * p := hq.trans' zero_le_one
    have hqpow : (m * p) ^ 2 ≤ (m * p) ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg (m * p)) (sub_nonneg.mpr hq)]
    apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (sq_nonneg σ) hm0.le) (Real.sqrt_nonneg _))
    have hleft : (8 * Real.sqrt (d : ℝ) * (m * p / 8)) ^ 2 = (d : ℝ) * (m * p) ^ 2 := by
      ring_nf
      rw [Real.sq_sqrt hd0.le]
      ring
    have hright : ((σ ^ 2 * m) * Real.sqrt (n : ℝ)) ^ 2 = (d : ℝ) * (m * p) ^ 3 := by
      rw [mul_pow, Real.sq_sqrt hn0.le, mul_pow, mul_pow, hp3]
      rw [← hmd]
      ring
    rw [hleft, hright]
    exact mul_le_mul_of_nonneg_left hqpow hd0.le

private lemma growth_effective_size_tendsto
    (σ : ℕ → ℝ) (n : ℕ → ℕ)
    (hn : Tendsto (fun d : ℕ => (n d : ℝ) * (σ d) ^ (4 / 3 : ℝ) /
      ((d : ℝ) * Real.log (d : ℝ))) atTop atTop) :
    Tendsto (fun d : ℕ => ((n d : ℝ) / (d : ℝ)) * (σ d) ^ (4 / 3 : ℝ)) atTop atTop := by
  have hlog : Tendsto (fun d : ℕ => Real.log (d : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := hn.atTop_mul_atTop₀ hlog
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with d hd
  have hl : Real.log (d : ℝ) ≠ 0 := (Real.log_pos (Nat.one_lt_cast.mpr hd)).ne'
  field_simp

private lemma growth_log_dimension_ratio_tendsto
    (σ : ℕ → ℝ) (hσ : ∀ d, 0 < σ d) (hσ1 : ∀ d, σ d ≤ 1) (n : ℕ → ℕ)
    (hn : Tendsto (fun d : ℕ => (n d : ℝ) * (σ d) ^ (4 / 3 : ℝ) /
      ((d : ℝ) * Real.log (d : ℝ))) atTop atTop) :
    Tendsto (fun d : ℕ => Real.log (d : ℝ) / ((n d : ℝ) / (d : ℝ))) atTop (𝓝 0) := by
  have hrec := hn.inv_tendsto_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrec
  · filter_upwards [eventually_gt_atTop (1 : ℕ)] with d hd
    exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (le_of_lt hd)))
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · filter_upwards [eventually_gt_atTop (1 : ℕ), growth_implies_eventually_positive_columns σ hσ n hn] with d hd hnd
    have hd0 : 0 < (d : ℝ) := Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one hd)
    have hn0 : 0 < (n d : ℝ) := Nat.cast_pos.mpr hnd
    have hl : 0 < Real.log (d : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hd)
    have hp0 : 0 < (σ d) ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos (hσ d) _
    have hp1 := (noise_power_le (hσ d) (hσ1 d)).2.2
    have he : ((n d : ℝ) * (σ d) ^ (4 / 3 : ℝ) / ((d : ℝ) * Real.log (d : ℝ)))⁻¹ =
        Real.log (d : ℝ) / (((n d : ℝ) / (d : ℝ)) * (σ d) ^ (4 / 3 : ℝ)) := by
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      ring
    change Real.log (d : ℝ) / ((n d : ℝ) / (d : ℝ)) ≤
      ((n d : ℝ) * (σ d) ^ (4 / 3 : ℝ) / ((d : ℝ) * Real.log (d : ℝ)))⁻¹
    rw [he]
    apply div_le_div_of_nonneg_left hl.le (mul_pos (div_pos hn0 hd0) hp0)
    exact mul_le_of_le_one_right (div_nonneg hn0.le hd0.le) hp1

private lemma effective_size_lower_variance {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hq : 1 ≤ ((n : ℝ) / (d : ℝ)) * σ ^ (4 / 3 : ℝ)) :
    let m := (n : ℝ) / (d : ℝ)
    let V := σ ^ 2 * m
    1 / m ≤ V ∧ V ≤ m := by
  have h := dimension_ratio_properties hd hn hσ hσ1 hq
  dsimp only at h ⊢
  constructor
  · rw [div_le_iff₀ (div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hd))]
    have hq2 : (1 : ℝ) ≤ (((n : ℝ) / (d : ℝ)) * σ ^ (4 / 3 : ℝ)) ^ 2 := by nlinarith
    nlinarith [h.2.2.2.1]
  · exact h.2.2.1

private lemma tolerance_log_bound {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hq : 1 ≤ ((n : ℝ) / (d : ℝ)) * σ ^ (4 / 3 : ℝ)) :
    let m := (n : ℝ) / (d : ℝ)
    let V := σ ^ 2 * m
    0 ≤ Real.log ((V + 1) / smallTolerance d V) ∧
      Real.log ((V + 1) / smallTolerance d V) ≤
        2 * Real.log (d : ℝ) + 2 * Real.log (m + 1) := by
  dsimp only
  let m := (n : ℝ) / (d : ℝ)
  let V := σ ^ 2 * m
  have hm : 0 < m := div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hd)
  have hV : 0 < V := mul_pos (sq_pos_of_pos hσ) hm
  have heps := smallTolerance_pos hd hV
  have heps1 : smallTolerance d V ≤ 1 := smallTolerance_le_one hd
  have hm1 : 1 ≤ m := (dimension_ratio_properties hd hn hσ hσ1 hq).1
  obtain ⟨hlo, hhi⟩ := effective_size_lower_variance hd hn hσ hσ1 hq
  change 1 / m ≤ V at hlo
  change V ≤ m at hhi
  constructor
  · apply Real.log_nonneg
    rw [le_div_iff₀ heps]
    linarith
  · have hmin : 1 / (m + 1) ≤ min 1 V := by
      apply le_min
      · rw [div_le_one (by positivity : 0 < m + 1)]
        linarith
      · exact (one_div_le_one_div_of_le hm (by linarith : m ≤ m + 1)).trans hlo
    have hden : 0 < min (1 : ℝ) V := lt_min zero_lt_one hV
    have hratio : (V + 1) / smallTolerance d V ≤ (d : ℝ) ^ 2 * (m + 1) ^ 2 := by
      unfold smallTolerance
      rw [div_div_eq_mul_div, div_le_iff₀ hden]
      have hminmul : 1 ≤ (m + 1) * min 1 V := by
        simpa only [mul_comm] using (div_le_iff₀ (by positivity : 0 < m + 1)).mp hmin
      have hpos : 0 ≤ (d : ℝ) ^ 2 * (m + 1) := by positivity
      have h := mul_le_mul_of_nonneg_left hminmul hpos
      have h' := mul_le_mul_of_nonneg_right (add_le_add hhi (le_rfl : (1 : ℝ) ≤ 1)) (sq_nonneg (d : ℝ))
      nlinarith
    have h := Real.log_le_log (div_pos (by positivity) heps) hratio
    have hlog : Real.log ((d : ℝ) ^ 2 * (m + 1) ^ 2) =
        2 * Real.log (d : ℝ) + 2 * Real.log (m + 1) := by
      rw [Real.log_mul (pow_ne_zero _ (Nat.cast_pos.mpr hd).ne') (pow_ne_zero _ (by positivity)),
        Real.log_pow, Real.log_pow]
      norm_num
    exact h.trans_eq hlog

private lemma rare_pair_term_eq_exp {d n : ℕ} (hd : 0 < d) {V : ℝ} (hV : 0 < V) :
    4 * Real.exp (-(n : ℝ) / 64) /
      ((smallTolerance d V / (V + 1)) ^ d * Real.exp (-41 * (d : ℝ) / V)) =
      4 * Real.exp (-(n : ℝ) / 64 +
        (d : ℝ) * Real.log ((V + 1) / smallTolerance d V) + 41 * (d : ℝ) / V) := by
  have hε : 0 < smallTolerance d V := smallTolerance_pos hd hV
  have hVp : 0 < V + 1 := by positivity
  have hpow : (smallTolerance d V / (V + 1)) ^ d =
      Real.exp ((d : ℝ) * Real.log (smallTolerance d V / (V + 1))) := by
    rw [Real.exp_nat_mul, Real.exp_log (div_pos hε hVp)]
  have hlog : Real.log ((V + 1) / smallTolerance d V) = -Real.log (smallTolerance d V / (V + 1)) := by
    rw [Real.log_div hVp.ne' hε.ne', Real.log_div hε.ne' hVp.ne']
    ring
  rw [hpow, hlog, ← Real.exp_add, div_eq_mul_inv, ← Real.exp_neg, mul_assoc,
    ← Real.exp_add]
  congr 1
  congr 1
  ring

private lemma log_add_one_div_self_tendsto :
    Tendsto (fun m : ℝ => Real.log (m + 1) / m) atTop (𝓝 0) := by
  have hlog : Tendsto (fun m : ℝ => Real.log m / m) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hadd : Tendsto (fun m : ℝ => m + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have hmul := (hlog.comp hadd).mul
    ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).add
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun m : ℝ => 1 / m) atTop (𝓝 0)))
  simp only [zero_mul, add_zero] at hmul
  apply hmul.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
  have hp : m + 1 ≠ 0 := by positivity
  dsimp only [Function.comp_apply]
  field_simp

private lemma growth_rare_pair_term_tendsto
    (σ : ℕ → ℝ) (hσ : ∀ d, 0 < σ d) (hσ1 : ∀ d, σ d ≤ 1) (n : ℕ → ℕ)
    (hn : Tendsto (fun d : ℕ => (n d : ℝ) * (σ d) ^ (4 / 3 : ℝ) /
      ((d : ℝ) * Real.log (d : ℝ))) atTop atTop) :
    Tendsto (fun d : ℕ =>
      let V := (σ d) ^ 2 * ((n d : ℝ) / (d : ℝ))
      4 * Real.exp (-(n d : ℝ) / 64) /
        ((smallTolerance d V / (V + 1)) ^ d * Real.exp (-41 * (d : ℝ) / V))) atTop (𝓝 0) := by
  let m : ℕ → ℝ := fun d => (n d : ℝ) / (d : ℝ)
  let q : ℕ → ℝ := fun d => m d * (σ d) ^ (4 / 3 : ℝ)
  let V : ℕ → ℝ := fun d => (σ d) ^ 2 * m d
  have hm : Tendsto m atTop atTop := growth_implies_columns_over_dimension σ hσ hσ1 n hn
  have hq : Tendsto q atTop atTop := growth_effective_size_tendsto σ n hn
  have hl1 : Tendsto (fun d : ℕ => Real.log (d : ℝ) / m d) atTop (𝓝 0) :=
    growth_log_dimension_ratio_tendsto σ hσ hσ1 n hn
  have hl2 : Tendsto (fun d : ℕ => Real.log (m d + 1) / m d) atTop (𝓝 0) :=
    log_add_one_div_self_tendsto.comp hm
  have hq2 : Tendsto (fun d => (q d) ^ 2) atTop atTop := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hq
  have hb : Tendsto (fun d : ℕ => 2 * (Real.log (d : ℝ) / m d) +
      2 * (Real.log (m d + 1) / m d) + 41 / (q d) ^ 2) atTop (𝓝 0) := by
    convert ((hl1.const_mul 2).add (hl2.const_mul 2)).add
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (41 : ℝ)) atTop (𝓝 41)).div_atTop hq2) using 1
    norm_num
  have hnn : Tendsto (fun d => (n d : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hm
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
    exact div_le_self (Nat.cast_nonneg _) (Nat.one_le_cast.mpr hd)
  have hbound : ∀ᶠ d in atTop,
      (4 * Real.exp (-(n d : ℝ) / 64) /
        ((smallTolerance d (V d) / (V d + 1)) ^ d * Real.exp (-41 * (d : ℝ) / V d))) ≤
        4 * Real.exp (-(n d : ℝ) / 128) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), growth_implies_eventually_positive_columns σ hσ n hn,
      hq.eventually_ge_atTop 1, hb.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 128 by positivity))]
      with d hd hnd hqd hbd
    have hd0 : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
    have hn0 : 0 < (n d : ℝ) := Nat.cast_pos.mpr hnd
    have hm0 : 0 < m d := div_pos hn0 hd0
    have hV0 : 0 < V d := mul_pos (sq_pos_of_pos (hσ d)) hm0
    have hq0 : 0 < q d := zero_lt_one.trans_le hqd
    have hqV := (dimension_ratio_properties hd hnd (hσ d) (hσ1 d) hqd).2.2.2.1
    have hlog := (tolerance_log_bound hd hnd (hσ d) (hσ1 d) hqd).2
    have hmd : m d * (d : ℝ) = n d := div_mul_cancel₀ _ hd0.ne'
    have hVratio : 41 / (m d * V d) ≤ 41 / (q d) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hq0) hqV
    have hcombined : Real.log ((V d + 1) / smallTolerance d (V d)) / m d +
        41 / (m d * V d) ≤ 1 / 128 := by
      have hh := div_le_div_of_nonneg_right hlog hm0.le
      have he : (2 * Real.log (d : ℝ) + 2 * Real.log (m d + 1)) / m d =
          2 * (Real.log (d : ℝ) / m d) + 2 * (Real.log (m d + 1) / m d) := by ring
      rw [he] at hh
      linarith
    rw [rare_pair_term_eq_exp hd hV0]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
    have hh := mul_le_mul_of_nonneg_left hcombined hn0.le
    have he : (n d : ℝ) * (Real.log ((V d + 1) / smallTolerance d (V d)) / m d +
        41 / (m d * V d)) =
        (d : ℝ) * Real.log ((V d + 1) / smallTolerance d (V d)) + 41 * (d : ℝ) / V d := by
      rw [← hmd]
      field_simp
    rw [he] at hh
    linarith
  have hupper : Tendsto (fun d : ℕ => 4 * Real.exp (-(n d : ℝ) / 128)) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hnn.atTop_mul_const (show (0 : ℝ) < 1 / 128 by positivity))).const_mul 4
    simpa only [Function.comp_apply, mul_zero, div_eq_mul_inv, one_mul, neg_mul] using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper _ hbound
  apply Eventually.of_forall
  intro d
  have hV0 : 0 ≤ V d := mul_nonneg (sq_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have heps : 0 ≤ smallTolerance d (V d) := div_nonneg (le_min zero_le_one hV0) (sq_nonneg _)
  exact div_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
    (mul_nonneg (pow_nonneg (div_nonneg heps (by linarith : 0 ≤ V d + 1)) _) (Real.exp_pos _).le)

private lemma growth_typical_pair_term_tendsto
    (q : ℕ → ℝ) (hq : Tendsto q atTop atTop) :
    Tendsto (fun d : ℕ => Real.exp (34 / (d : ℝ)) *
      (Real.exp ((128 * Real.log 8) / (q d / 8)) + 1 / ((q d / 8) / 128 - 1))) atTop (𝓝 1) := by
  have hL : Tendsto (fun d => q d / 8) atTop atTop :=
    (tendsto_div_const_atTop_of_pos (by positivity : (0 : ℝ) < 8)).mpr hq
  have hden : Tendsto (fun d => (q d / 8) / 128 - 1) atTop atTop := by
    have hh := (tendsto_div_const_atTop_of_pos (by positivity : (0 : ℝ) < 128)).mpr hL
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1 : ℝ) hh
  have h34 : Tendsto (fun d : ℕ => (34 : ℝ) / (d : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun d => (128 * Real.log 8) / (q d / 8)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hL
  have hrec : Tendsto (fun d => 1 / ((q d / 8) / 128 - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have h := (Real.continuous_exp.continuousAt.tendsto.comp h34).mul
    ((Real.continuous_exp.continuousAt.tendsto.comp hlog).add hrec)
  simpa only [Function.comp_apply, Real.exp_zero, add_zero, one_mul] using h

private lemma noise_total_variance (d n : ℕ) (σ : ℝ) :
    (Real.toNNReal (σ ^ 2 / (d : ℝ)) : ℝ) * (n : ℝ) = σ ^ 2 * ((n : ℝ) / (d : ℝ)) := by
  rw [Real.coe_toNNReal _ (div_nonneg (sq_nonneg σ) (Nat.cast_nonneg d))]
  ring

private lemma smoothed_failure_eventually
    (σ : ℕ → ℝ) (hσ : ∀ d, 0 < σ d) (hσ1 : ∀ d, σ d ≤ 1) (n : ℕ → ℕ)
    (hn : Tendsto (fun d : ℕ => (n d : ℝ) * (σ d) ^ (4 / 3 : ℝ) /
      ((d : ℝ) * Real.log (d : ℝ))) atTop atTop)
    (M : (d : ℕ) → Matrix (Fin d) (Fin (n d)) ℝ)
    (hM : ∀ d, ColumnAdmissible (M d)) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ d in atTop, matrixEntryLaw d (n d) (Real.toNNReal ((σ d) ^ 2 / (d : ℝ)))
        {R | ¬ discrepancy (M d + Matrix.of R) ≤ ENNReal.ofReal (d : ℝ)⁻¹} ≤
          ENNReal.ofReal (err d) := by
  let q : ℕ → ℝ := fun d => ((n d : ℝ) / (d : ℝ)) * (σ d) ^ (4 / 3 : ℝ)
  let V : ℕ → ℝ := fun d => (σ d) ^ 2 * ((n d : ℝ) / (d : ℝ))
  let rare : ℕ → ℝ := fun d => 4 * Real.exp (-(n d : ℝ) / 64) /
    ((smallTolerance d (V d) / (V d + 1)) ^ d * Real.exp (-41 * (d : ℝ) / V d))
  let typical : ℕ → ℝ := fun d => Real.exp (34 / (d : ℝ)) *
    (Real.exp ((128 * Real.log 8) / (q d / 8)) + 1 / ((q d / 8) / 128 - 1))
  have hq : Tendsto q atTop atTop := growth_effective_size_tendsto σ n hn
  have hr : Tendsto rare atTop (𝓝 0) := growth_rare_pair_term_tendsto σ hσ hσ1 n hn
  have ht : Tendsto typical atTop (𝓝 1) := growth_typical_pair_term_tendsto q hq
  refine ⟨fun d => rare d + typical d - 1, ?_, ?_⟩
  · simpa only [zero_add, sub_self] using (hr.add ht).sub_const 1
  · filter_upwards [eventually_gt_atTop (0 : ℕ), growth_implies_eventually_positive_columns σ hσ n hn,
      hq.eventually_gt_atTop 1024] with d hd hnd hqd
    let v := Real.toNNReal ((σ d) ^ 2 / (d : ℝ))
    have hv : v ≠ 0 := (Real.toNNReal_pos.mpr
      (div_pos (sq_pos_of_pos (hσ d)) (Nat.cast_pos.mpr hd))).ne'
    have hsize := dimension_ratio_properties hd hnd (hσ d) (hσ1 d) (show 1 ≤ q d by linarith)
    have hvar : (v : ℝ) * (n d : ℝ) = V d := noise_total_variance d (n d) (σ d)
    have hL : 128 < q d / 8 := by linarith
    have h1 : (d : ℝ) * (q d / 8) ≤ n d := hsize.2.2.2.2.1
    have h2 : 8 * Real.sqrt (d : ℝ) * (q d / 8) ≤ (v : ℝ) * (n d : ℝ) * Real.sqrt (n d : ℝ) := by
      rw [hvar]
      exact hsize.2.2.2.2.2
    have h := finite_smoothed_failure hd hnd (M d) (hM d) hv (q d / 8) hL h1 h2
    dsimp only at h
    rw [hvar] at h
    apply le_trans _ h
    apply measure_mono
    intro R hR hsmall
    exact hR (hsmall.trans (ENNReal.ofReal_le_ofReal (smallTolerance_le_inverse hd)))

/-- **The smoothed Komlós theorem.** Suppose the columns of `M d` have Euclidean norm at most
one, the noise scales satisfy `0 < σ d ≤ 1`, and `n d * (σ d)^(4/3) / (d * log d)` tends to
infinity. Under independent centered Gaussian perturbations with entry variance `(σ d)^2 / d`,
the probability that the perturbed matrix has discrepancy at most `1 / d` tends to one. -/
public theorem tendsto_measure_discrepancy_add_gaussian_le_inv
    (σ : ℕ → ℝ) (n : ℕ → ℕ) (M : (d : ℕ) → Matrix (Fin d) (Fin (n d)) ℝ)
    (hσ : ∀ d, 0 < σ d) (hσ_le : ∀ d, σ d ≤ 1)
    (hn : Tendsto
      (fun d : ℕ => (n d : ℝ) * (σ d) ^ (4 / 3 : ℝ) /
        ((d : ℝ) * Real.log (d : ℝ))) atTop atTop)
    (hM : ∀ d, ColumnAdmissible (M d)) :
    Tendsto
      (fun d : ℕ => (Measure.pi fun _ : Fin d => Measure.pi fun _ : Fin (n d) =>
        gaussianReal 0 (Real.toNNReal ((σ d) ^ 2 / (d : ℝ))))
        {R | discrepancy (M d + Matrix.of R) ≤ ENNReal.ofReal (d : ℝ)⁻¹})
      atTop (𝓝 1) := by
  obtain ⟨err, herr, hbound⟩ := smoothed_failure_eventually σ hσ hσ_le n hn M hM
  exact success_tendsto_one_of_failure_bound
    (fun d => matrixEntryLaw d (n d) (Real.toNNReal ((σ d) ^ 2 / (d : ℝ))))
    (fun d => {R | discrepancy (M d + Matrix.of R) ≤ ENNReal.ofReal (d : ℝ)⁻¹})
    (fun d => measurableSet_discrepancy_add_le (M d) _) err herr hbound

end

end MatrixDiscrepancy
