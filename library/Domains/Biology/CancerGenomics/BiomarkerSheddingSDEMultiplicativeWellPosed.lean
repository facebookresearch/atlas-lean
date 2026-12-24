/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.BiomarkerSheddingSDE
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Probability.Independence.Basic
import MathlibExt.Probability.ItoFormula
import MathlibExt.Probability.ItoIntegralProperties
import MathlibExt.Probability.SDE.TimeIntegrals
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Order.Interval.Set.Union
import Mathlib.Probability.Independence.Integration

/-!
# Well-posedness and explicit form of the multiplicative-noise biomarker SDE

The propagator factors the explicit path into an exponential and a time primitive.
On uniform partitions, the centered exponential remainder has vanishing total
second moment. This identifies the left-point sums with the Itô integral in the
equation. Uniqueness follows from the Itô isometry and an integral inequality
for the squared difference of two solutions.

## References

* P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics
to infer biomarker release", Bulletin of Mathematical Biology (2026),
<https://doi.org/10.1007/s11538-026-01665-9>, Theorem 3, Eq. (5), and Appendix B.1.1.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Domains.Biology.CancerGenomics.BiomarkerSheddingSDE

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.BiomarkerSheddingSDEWanted

section Helpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {f : ℝ → ℝ} {σ η c₀ : ℝ}

private theorem propagator_factor (t : ℝ≥0) (ω : Ω) :
    multPath σ η c₀ f W t ω = propagator σ η W 0 t ω *
      (c₀ + ∫ u in (0 : ℝ)..t, f u / propagator σ η W 0 u.toNNReal ω) := by
  unfold multPath
  rw [mul_add, ← intervalIntegral.integral_const_mul]
  congr 1
  · ring
  · refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have h : propagator σ η W u.toNNReal t ω =
        propagator σ η W 0 t ω / propagator σ η W 0 u.toNNReal ω := by
      unfold propagator
      rw [← Real.exp_sub]
      congr 1
      ring
    rw [h]
    ring

private theorem progressive_time (g : ℝ → ℝ) (hg : Continuous g) :
    IsProgressive F (fun t (_ : Ω) ↦ g t) :=
  (show Adapted F (fun t (_ : Ω) ↦ g t) from fun _ ↦ measurable_const).stronglyAdapted
    |>.isStronglyProgressive_of_continuous (fun _ ↦ hg.comp NNReal.continuous_coe)
    |>.isProgressive

private theorem multPath_regular (hWc : ∀ ω, Continuous (W · ω)) (hWF : Adapted F W)
    (hf : Continuous f) :
    IsProgressive F (multPath σ η c₀ f W) ∧ ∀ ω, Continuous (multPath σ η c₀ f W · ω) := by
  let E : ℝ≥0 → Ω → ℝ := propagator σ η W 0
  have hE : ∀ ω, Continuous (E · ω) := by
    intro ω
    have := hWc ω
    dsimp [E, propagator]
    fun_prop
  have hEF : Adapted F E := by
    intro t
    have ht := hWF t
    have h0 := (hWF 0).mono (F.mono (zero_le : 0 ≤ t)) le_rfl
    change Measurable[F t] (fun ω ↦ Real.exp
      (σ * (W t ω - W 0 ω) - (η + σ ^ 2 / 2) * ((t : ℝ) - (0 : ℝ≥0))))
    exact (Real.continuous_exp.measurable.comp
      (((ht.sub h0).const_mul σ).sub_const _))
  have hp := hEF.stronglyAdapted.isStronglyProgressive_of_continuous hE |>.isProgressive
  let A : ℝ≥0 → Ω → ℝ := fun t ω ↦ f t / E t ω
  have hA : ∀ ω, Continuous (A · ω) := fun ω ↦
    (hf.comp NNReal.continuous_coe).div (hE ω) fun _ ↦ (Real.exp_pos _).ne'
  have hAp : IsProgressive F A := fun t ↦ (progressive_time f hf t).div (hp t)
  have heq : multPath σ η c₀ f W =
      fun t ω ↦ E t ω * (c₀ + ∫ u in (0 : ℝ)..t, A u.toNNReal ω) := by
    funext t ω
    rw [propagator_factor]
    congr 2
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le t.coe_nonneg] at hu
    simp only [A, E, Real.coe_toNNReal u hu.1]
  rw [heq]
  exact ⟨hp.mul ((isProgressive_const F c₀).add (IsProgressive.timeIntegral hAp hA)), fun ω ↦
    (hE ω).mul (continuous_const.add (continuous_timeIntegral (hA ω)))⟩

private theorem multPath_zero (ω : Ω) : multPath σ η c₀ f W 0 ω = c₀ := by
  simp [multPath, propagator]

private theorem multPath_lintegral_sq [IsProbabilityMeasure P] (hW : IsBrownianReal W P)
    (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω, Continuous (W · ω)) (hf : Continuous f)
    (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t) (hc₀ : 0 ≤ c₀) (t : ℝ≥0) :
    (∫⁻ ω, ‖multPath σ η c₀ f W t ω‖ₑ ^ 2 ∂P) =
      ENNReal.ofReal (multVariance σ η c₀ f t + meanCurve η c₀ f t ^ 2) := by
  obtain ⟨hL, hvar⟩ := variance_multPath (σ := σ) (η := η)
    hW.toIsPreBrownianReal hWm hWc hf hf0 hc₀ t
  rw [variance_eq_sub hL, integral_multPath hW.toIsPreBrownianReal hWm hWc hf hf0 hc₀ t] at hvar
  simp only [Pi.pow_apply] at hvar
  have he := sub_eq_iff_eq_add.mp hvar
  simp only [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [← ofReal_integral_eq_lintegral_ofReal hL.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _), he]

private theorem ito_zero_time (hW : IsBrownianReal W P) (hWF : Adapted F W)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance) (F s) P)
    (H : ℝ≥0 → Ω → ℝ) :
    itoIntegral P F W H 0 =ᵐ[P] 0 := by
  let K : ElementaryIntegrand F := ElementaryIntegrand.single 0 0 le_rfl (fun _ ↦ 0)
    measurable_const 0 (fun _ ↦ by simp)
  have he := itoIntegralL2_congr hW.toIsPreBrownianReal hWF hInd (H := H) (K := K.toProcess)
    (t := 0) (by simp)
  calc
    _ =ᵐ[P] itoIntegralL2 P F W H 0 := itoIntegral_ae_eq P F W H 0
    _ =ᵐ[P] itoIntegralL2 P F W K.toProcess 0 := he ▸ EventuallyEq.rfl
    _ =ᵐ[P] itoIntegral P F W K.toProcess 0 := (itoIntegral_ae_eq P F W K.toProcess 0).symm
    _ =ᵐ[P] K.itoIntegral W 0 := itoIntegral_toProcess_ae_eq hW.toIsPreBrownianReal hWF hInd K 0
    _ =ᵐ[P] 0 := by simp [K]

/-! ### Second moments and uniqueness -/

private theorem energy_swap [IsFiniteMeasure P] {H K : ℝ≥0 → Ω → ℝ}
    (hH : IsProgressive F H) (hK : IsProgressive F K) (t : ℝ≥0) :
    integrandDist P H K t =
      ∫⁻ u in Ioc (0 : ℝ) t, ∫⁻ ω, ‖H u.toNNReal ω - K u.toNNReal ω‖ₑ ^ 2 ∂P := by
  have hm := ((IsProgressive.measurable_toNNReal hH).sub
    (IsProgressive.measurable_toNNReal hK)).eNorm.pow_const 2
  exact lintegral_lintegral_swap (hm.comp measurable_swap).aemeasurable

private theorem multPath_energy [IsProbabilityMeasure P] (hW : IsBrownianReal W P)
    (hWc : ∀ ω, Continuous (W · ω)) (hWF : Adapted F W) (hf : Continuous f)
    (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t) (hc₀ : 0 ≤ c₀) (t : ℝ≥0) :
    integrandDist P (multPath σ η c₀ f W) (fun _ _ ↦ 0) t ≠ ⊤ := by
  have hm (u : ℝ≥0) : Measurable (W u) := (hWF u).mono (F.le u) le_rfl
  let v := fun r ↦ multVariance σ η c₀ f r + meanCurve η c₀ f r ^ 2
  have hv : Continuous v := continuous_iff_continuousAt.2 fun r ↦
    ((multSecondMoment_ode hf σ η c₀).2.1 r).continuousAt
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (t : ℝ))).bddAbove_image hv.continuousOn
  rw [energy_swap (multPath_regular hWc hWF hf).1 (isProgressive_const F 0)]
  apply ne_top_of_le_ne_top (b := ENNReal.ofReal M * (t : ℝ≥0∞)) (by finiteness)
  calc
    _ ≤ ∫⁻ _u in Ioc (0 : ℝ) t, ENNReal.ofReal M := by
      apply setLIntegral_mono' measurableSet_Ioc
      intro u hu
      simp only [sub_zero, multPath_lintegral_sq hW hm hWc hf hf0 hc₀, Real.coe_toNNReal u hu.1.le]
      exact ENNReal.ofReal_le_ofReal (hM ⟨u, ⟨hu.1.le, hu.2⟩, rfl⟩)
    _ = _ := by simp [Real.volume_Ioc]

private theorem energy_scale (a : ℝ) (H K : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) :
    integrandDist P (fun s ω ↦ a * H s ω) (fun s ω ↦ a * K s ω) t =
      ‖a‖ₑ^2 * integrandDist P H K t := by
  simp only [integrandDist, ← mul_sub, eNorm_mul, mul_pow]
  simp_rw [lintegral_const_mul' _ _ (by finiteness : ‖a‖ₑ ^ 2 ≠ ⊤)]

private theorem enorm_add_sq_le (a b : ℝ) : ‖a + b‖ₑ ^ 2 ≤ 2 * ‖a‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2 := by
  simp only [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (a - b)])

private theorem lintegral_volterra_zero {g : ℝ → ℝ≥0∞}
    {T : ℝ} (hT : 0 ≤ T) {k : ℝ≥0} (hfin : (∫⁻ u in Ioc 0 T, g u) ≠ ⊤)
    (h : ∀ u ∈ Ioc 0 T, g u ≤ (k : ℝ≥0∞) * ∫⁻ v in Ioc 0 u, g v) :
    (∫⁻ u in Ioc 0 T, g u) = 0 := by
  let d : ℝ := 1 / ((k : ℝ) + 1)
  have hd : 0 < d := by dsimp [d]; positivity
  have hk : (k : ℝ) * d < 1 := by
    dsimp [d]
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  let x (n : ℕ) := min T ((n : ℝ) * d)
  let J (t : ℝ) := ∫⁻ u in Ioc 0 t, g u
  have hx0 (n : ℕ) : 0 ≤ x n := le_min hT (by positivity)
  have hxT (n : ℕ) : x n ≤ T := min_le_left _ _
  have hxle (n : ℕ) : x n ≤ x (n+1) := by
    dsimp [x]
    gcongr
    omega
  have hxstep (n : ℕ) : x (n+1) - x n ≤ d := by
    dsimp [x]
    push_cast
    rw [add_mul, one_mul]
    by_cases hn : T ≤ (n : ℝ) * d
    · rw [min_eq_left hn, min_eq_left (by linarith)]
      linarith
    · rw [min_eq_right (le_of_not_ge hn)]
      linarith [min_le_right T ((n : ℝ) * d + d)]
  have hJ : ∀ n, J (x n) = 0 := by
    intro n
    induction n with
    | zero => simp [J, x, min_eq_right hT]
    | succ n ih =>
      have hfin' : J (x (n+1)) ≠ ⊤ :=
        ne_top_of_le_ne_top hfin (lintegral_mono_set (Ioc_subset_Ioc_right (hxT _)))
      have hbound : J (x (n+1)) ≤
          (k : ℝ≥0∞) * ENNReal.ofReal d * J (x (n+1)) := by
        have hsplit : J (x (n+1)) = ∫⁻ u in Ioc (x n) (x (n+1)), g u := by
          unfold J at ih ⊢
          rw [← Ioc_union_Ioc_eq_Ioc (hx0 n) (hxle n),
            lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl), ih, zero_add]
        calc
          J (x (n+1)) = _ := hsplit
          _ ≤ ∫⁻ _u in Ioc (x n) (x (n+1)), (k : ℝ≥0∞) * J (x (n+1)) := by
            apply setLIntegral_mono' measurableSet_Ioc
            intro u hu
            exact (h u ⟨(hx0 n).trans_lt hu.1, hu.2.trans (hxT _)⟩).trans
              (by gcongr; exact lintegral_mono_set (Ioc_subset_Ioc_right hu.2))
          _ ≤ _ := by
            simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
            rw [mul_right_comm]
            gcongr
            exact hxstep n
      by_contra hn
      have hk' : (k : ℝ≥0∞) * ENNReal.ofReal d < 1 := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul k.coe_nonneg, ← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).2 hk
      have hc := ENNReal.mul_lt_mul_right hn hfin' hk'
      exact (not_lt_of_ge hbound) (by simpa [mul_comm] using hc)
  obtain ⟨n, hn⟩ := exists_nat_gt (T / d)
  have hxn : x n = T := min_eq_left (le_of_lt ((div_lt_iff₀ hd).1 hn))
  simpa only [hxn] using hJ n

private theorem moment_finite {H : Ω → ℝ} (h : MemLp H 2 P) :
    (∫⁻ ω, ‖H ω‖ₑ ^ 2 ∂P) ≠ ⊤ := by
  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using
    ((eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      h.aestronglyMeasurable).1 h.eLpNorm_lt_top).ne

private theorem ae_eq_of_sq_zero {H : Ω → ℝ} (hH : Measurable H)
    (h : ∫⁻ ω, ‖H ω‖ₑ ^ 2 ∂P = 0) : H =ᵐ[P] 0 := by
  filter_upwards [(lintegral_eq_zero_iff' (hH.eNorm.pow_const 2).aemeasurable).1 h] with ω hω
  simpa using hω

private theorem ae_eq_all_of_continuous {X Y : ℝ≥0 → Ω → ℝ}
    (hX : ∀ᵐ ω ∂P, Continuous (X · ω)) (hY : ∀ᵐ ω ∂P, Continuous (Y · ω))
    (h : ∀ t, X t =ᵐ[P] Y t) : ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  obtain ⟨s, hs, hd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let := hs.to_subtype
  have hae : ∀ᵐ ω ∂P, ∀ t : s, X t ω = Y t ω := ae_all_iff.2 fun t : s ↦ h t
  filter_upwards [hX, hY, hae] with ω hXω hYω heq
  have hclosed := isClosed_eq hXω hYω
  have hsub : closure s ⊆ {t | X t ω = Y t ω} :=
    closure_minimal (fun t ht ↦ heq ⟨t, ht⟩) hclosed
  exact fun t ↦ hsub (hd t)

private theorem solution_delta (hW : IsBrownianReal W P) (hWF : Adapted F W)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance) (F s) P)
    (hf : Continuous f) {C D : ℝ≥0 → Ω → ℝ}
    (hC : IsSolutionFrom P F W f η (fun y ↦ σ * y) 0 c₀ C)
    (hD : IsSolutionFrom P F W f η (fun y ↦ σ * y) 0 c₀ D) (t : ℝ≥0) :
    (fun ω ↦ C t ω - D t ω) =ᵐ[P] fun ω ↦
      (∫ u in (0 : ℝ)..t, -η * (C u.toNNReal ω - D u.toNNReal ω)) +
      (itoIntegral P F W (fun u ω' ↦ σ * C u ω') t ω -
        itoIntegral P F W (fun u ω' ↦ σ * D u ω') t ω) := by
  filter_upwards [hC.2.1, hD.2.1, hC.2.2.2.2 t zero_le, hD.2.2.2.2 t zero_le,
    ito_zero_time hW hWF hInd (fun u ω ↦ σ * C u ω),
    ito_zero_time hW hWF hInd (fun u ω ↦ σ * D u ω)] with ω hCc hDc hCt hDt hCz hDz
  have h₁ : Continuous fun u : ℝ ↦ f u - η * C u.toNNReal ω :=
    hf.sub (continuous_const.mul (hCc.comp continuous_real_toNNReal))
  have h₂ : Continuous fun u : ℝ ↦ f u - η * D u.toNNReal ω :=
    hf.sub (continuous_const.mul (hDc.comp continuous_real_toNNReal))
  have heq : (∫ u in (0 : ℝ)..t, -η * (C u.toNNReal ω - D u.toNNReal ω)) =
      (∫ u in (0 : ℝ)..t, f u - η * C u.toNNReal ω) -
      (∫ u in (0 : ℝ)..t, f u - η * D u.toNNReal ω) := by
    rw [← intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro u _
    ring
  rw [heq]
  change itoIntegral P F W _ _ ω = 0 at hCz hDz
  simp only [NNReal.coe_zero, hCz, hDz, sub_zero] at hCt hDt
  linarith

private theorem unique_multiplicative [IsProbabilityMeasure P] (hW : IsBrownianReal W P)
    (hWF : Adapted F W)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance) (F s) P)
    (hf : Continuous f) {C D : ℝ≥0 → Ω → ℝ}
    (hC : IsSolutionFrom P F W f η (fun y ↦ σ * y) 0 c₀ C)
    (hD : IsSolutionFrom P F W f η (fun y ↦ σ * y) 0 c₀ D) (T : ℝ≥0) :
    C T =ᵐ[P] D T := by
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ C t ω - D t ω
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ -η * X t ω
  have hCc : ∀ᵐ ω ∂P, Continuous (X · ω) := by
    filter_upwards [hC.2.1, hD.2.1] with ω h₁ h₂ using h₁.sub h₂
  have hΔ := solution_delta hW hWF hInd hf hC hD
  by_cases hσ : σ = 0
  · have he (t : ℝ≥0) : X t =ᵐ[P] fun ω ↦ ∫ u in (0 : ℝ)..t, Y u.toNNReal ω := by
      simpa [hσ, X, Y] using hΔ t
    have hYc : ∀ᵐ ω ∂P, Continuous fun t : ℝ≥0 ↦ ∫ u in (0 : ℝ)..t, Y u.toNNReal ω := by
      filter_upwards [hCc] with ω hc
      exact continuous_timeIntegral (continuous_const.mul hc)
    filter_upwards [ae_eq_all_of_continuous hCc hYc he, hCc] with ω heω hcω
    let q : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, Y u.toNNReal ω
    have hd (t : ℝ) : HasDerivAt q (Y t.toNNReal ω) t :=
      ((continuous_const.mul hcω).comp continuous_real_toNNReal).integral_hasStrictDerivAt 0 t
        |>.hasDerivAt
    have hq : q T = 0 := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (K := |η|) (a := 0) (b := (T : ℝ)) (f' := fun t ↦ Y t.toNNReal ω)
      (continuous_iff_continuousAt.2 fun t ↦ (hd t).continuousAt).continuousOn
      (fun t _ ↦ (hd t).hasDerivWithinAt) (by simp [q])
      (fun t ht ↦ by
        change |(-η) * X t.toNNReal ω| ≤ |η| * |q t|
        rw [abs_mul, abs_neg, heω, Real.coe_toNNReal t ht.1]) _ ⟨T.coe_nonneg, le_rfl⟩
    exact sub_eq_zero.mp ((heω T).trans hq)
  have hpC := hC.1
  have hpD := hD.1
  have hsC := (isProgressive_const F σ).mul hpC
  have hsD := (isProgressive_const F σ).mul hpD
  have hfC (t : ℝ≥0) : (∫⁻ ω, (∫⁻ u in Ioc (0 : ℝ) t, ‖σ * C u.toNNReal ω‖ₑ ^ 2) ∂P) ≠ ⊤ := by
    rw [← lintegral_itoIntegral_sq hW.toIsPreBrownianReal hWF hInd (hC.2.2.1 t)]
    exact moment_finite (memLp_itoIntegral P F W _ t)
  have hfD (t : ℝ≥0) : (∫⁻ ω, (∫⁻ u in Ioc (0 : ℝ) t, ‖σ * D u.toNNReal ω‖ₑ ^ 2) ∂P) ≠ ⊤ := by
    rw [← lintegral_itoIntegral_sq hW.toIsPreBrownianReal hWF hInd (hD.2.2.1 t)]
    exact moment_finite (memLp_itoIntegral P F W _ t)
  let E (t : ℝ≥0) := integrandDist P C D t
  have hE (t : ℝ≥0) : E t ≠ ⊤ := by
    have h := integrandDist_le (P := P) (Z := fun _ _ ↦ 0)
      (IsProgressive.measurable_toNNReal hsC) (IsProgressive.measurable_toNNReal hsD)
      measurable_const t
    have hfin := ne_top_of_le_ne_top
      (ENNReal.add_ne_top.2
        ⟨ENNReal.mul_ne_top (by norm_num) (by simpa [integrandDist] using hfC t),
          ENNReal.mul_ne_top (by norm_num) (by simpa [integrandDist] using hfD t)⟩) h
    rw [energy_scale] at hfin
    intro he
    apply hfin
    rw [show integrandDist P C D t = ⊤ from he, ENNReal.mul_top]
    simp [hσ]
  have hdrift (t : ℝ≥0) :
      (∫⁻ ω, ‖∫ u in (0 : ℝ)..t, Y u.toNNReal ω‖ₑ ^ 2 ∂P) ≤
        (t : ℝ≥0∞) * ‖η‖ₑ ^ 2 * E t := by
    calc
      _ ≤ ∫⁻ ω, (t : ℝ≥0∞) * (∫⁻ u in Ioc (0 : ℝ) t, ‖Y u.toNNReal ω‖ₑ ^ 2) ∂P := by
        apply lintegral_mono_ae
        filter_upwards [hCc] with ω hcω
        exact enorm_timeIntegral_sq_le (continuous_const.mul hcω) t
      _ = _ := by
        rw [lintegral_const_mul' _ _ (by simp), mul_assoc]
        simp_rw [E, Y, X, integrandDist, eNorm_mul, eNorm_neg, mul_pow,
          lintegral_const_mul' _ _ (by finiteness : ‖η‖ₑ ^ 2 ≠ ⊤)]
  let k : ℝ≥0 := 2 * T * ‖η‖₊ ^ 2 + 2 * ‖σ‖₊ ^ 2
  have hbound (t : ℝ≥0) (ht : t ≤ T) : (∫⁻ ω, ‖X t ω‖ₑ ^ 2 ∂P) ≤ (k : ℝ≥0∞) * E t := by
    let A := fun ω ↦ ∫ u in (0 : ℝ)..t, Y u.toNNReal ω
    let I := fun ω ↦ itoIntegral P F W (fun u ω' ↦ σ * C u ω') t ω -
      itoIntegral P F W (fun u ω' ↦ σ * D u ω') t ω
    have hI : (∫⁻ ω, ‖I ω‖ₑ ^ 2 ∂P) = ‖σ‖ₑ ^ 2 * E t := by
      rw [(itoIntegral_isometry_sub hW hWF hInd hsC hsD t (hfC t) (hfD t)).2]
      exact energy_scale σ C D t
    have hAp := IsProgressive.adapted_timeIntegral
      ((isProgressive_const F (-η)).mul (hpC.sub hpD)) t
    have hmA : Measurable A := hAp.mono (F.le t) le_rfl
    calc
      _ = ∫⁻ ω, ‖A ω + I ω‖ₑ ^ 2 ∂P :=
        lintegral_congr_ae ((hΔ t).mono fun ω hω ↦ congrArg (fun x : ℝ ↦ ‖x‖ₑ ^ 2) hω)
      _ ≤ ∫⁻ ω, (2 * ‖A ω‖ₑ ^ 2 + 2 * ‖I ω‖ₑ ^ 2) ∂P :=
        lintegral_mono fun ω ↦ enorm_add_sq_le _ _
      _ = 2 * (∫⁻ ω, ‖A ω‖ₑ ^ 2 ∂P) + 2 * (∫⁻ ω, ‖I ω‖ₑ ^ 2 ∂P) := by
        rw [lintegral_add_left ((hmA.eNorm.pow_const 2).const_mul _),
          lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num)]
      _ ≤ _ := by
        rw [hI]
        push_cast [k]
        change _ ≤ (2 * (T : ℝ≥0∞) * ‖η‖ₑ ^ 2 + 2 * ‖σ‖ₑ ^ 2) * E t
        rw [add_mul, mul_assoc (2 : ℝ≥0∞), mul_assoc (2 : ℝ≥0∞) (‖σ‖ₑ ^ 2)]
        have hstep : (t : ℝ≥0∞) * ‖η‖ₑ ^ 2 * E t ≤
            (T : ℝ≥0∞) * ‖η‖ₑ ^ 2 * E t := by
          gcongr
        rw [mul_assoc (2 : ℝ≥0∞) ((T : ℝ≥0∞) * ‖η‖ₑ ^ 2)]
        exact add_le_add (mul_le_mul_right ((hdrift t).trans hstep) 2) le_rfl
  have hzero : E T = 0 := by
    have hswap (t : ℝ≥0) := energy_swap (P := P) hpC hpD t
    change integrandDist P C D T = 0
    rw [hswap]
    apply lintegral_volterra_zero (k := k) T.coe_nonneg (by simpa only [← hswap] using hE T)
    intro u hu
    have hb := hbound u.toNNReal (Real.toNNReal_le_iff_le_coe.2 hu.2)
    change _ ≤ _ * integrandDist P C D u.toNNReal at hb
    rw [hswap, Real.coe_toNNReal u hu.1.le] at hb
    exact hb
  have htzero : (∫⁻ ω, ‖X T ω‖ₑ ^ 2 ∂P) = 0 := by
    simpa [hzero] using hbound T le_rfl
  have hm : Measurable (X T) := ((hpC.sub hpD).adapted T).mono (F.le T) le_rfl
  filter_upwards [ae_eq_of_sq_zero hm htzero] with ω hω using sub_eq_zero.mp hω

/-! ### The explicit path satisfies the stochastic integral equation -/

private noncomputable def exponentialRemainder (σ : ℝ) (v : ℝ≥0) (x : ℝ) : ℝ :=
  Real.exp (σ * x - σ ^ 2 * v / 2) - 1 - σ * x

private theorem gaussian_remainder (σ : ℝ) (v : ℝ≥0) :
    MemLp (exponentialRemainder σ v) 2 (gaussianReal 0 v) ∧
    (∫ x, exponentialRemainder σ v x ∂gaussianReal 0 v) = 0 ∧
    (∫ x, exponentialRemainder σ v x ^ 2 ∂gaussianReal 0 v) =
      Real.exp (σ ^ 2 * v) - 1 - σ ^ 2 * v := by
  let μ := gaussianReal 0 v
  let E := fun x : ℝ ↦ Real.exp (σ * x - σ ^ 2 * v / 2)
  have he (a : ℝ) : (∫ x, Real.exp (a * x) ∂μ) = Real.exp (v * a ^ 2 / 2) := by
    simpa only [mgf, zero_mul, zero_add] using
      congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := v)) a
  have hs (x : ℝ) : E x ^ 2 = Real.exp (-(σ ^ 2 * v)) * Real.exp ((2 * σ) * x) := by
    dsimp only [E]
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hE2 : Integrable (fun x ↦ E x ^ 2) μ := by
    simp_rw [hs]
    exact (integrable_exp_mul_gaussianReal _).const_mul _
  have hme : Measurable E := by dsimp [E]; fun_prop
  have hE : MemLp E 2 μ := (memLp_two_iff_integrable_sq hme.aestronglyMeasurable).2 hE2
  have hX : MemLp (fun x : ℝ ↦ x) 2 μ := memLp_id_gaussianReal 2
  have h1 : ∫ x, E x ∂μ = 1 := by
    simp only [E, Real.exp_sub]
    rw [integral_div, he, show (v : ℝ) * σ ^ 2 / 2 = σ ^ 2 * v / 2 by ring,
      div_self (Real.exp_pos _).ne']
  have h2 : ∫ x, E x ^ 2 ∂μ = Real.exp (σ ^ 2 * v) := by
    simp_rw [hs]
    rw [integral_const_mul, he, ← Real.exp_add]
    congr 1
    ring
  have h3 : ∫ x, x * E x ∂μ = v * σ := by
    have hh := deriv_mgf (X := fun x : ℝ ↦ x) (μ := μ) (t := σ) (by simp [μ])
    rw [show mgf (fun x : ℝ ↦ x) μ = fun a ↦ Real.exp (v * a ^ 2 / 2) by
      funext a; exact he a] at hh
    have hd : HasDerivAt (fun a : ℝ ↦ Real.exp (v * a ^ 2 / 2))
        (v * σ * Real.exp (v * σ ^ 2 / 2)) σ := by
      convert (((hasDerivAt_id σ).pow 2).const_mul (v : ℝ) |>.div_const 2).exp using 1 <;>
        simp [id]; ring
    rw [hd.deriv] at hh
    simp only [E, Real.exp_sub, ← mul_div_assoc]
    rw [integral_div, ← hh, mul_div_assoc,
      show (v : ℝ) * σ ^ 2 / 2 = σ ^ 2 * v / 2 by ring, div_self (Real.exp_pos _).ne',
      mul_one]
  have hZ : MemLp (fun x : ℝ ↦ σ * x) 2 μ := hX.const_mul _
  have h0 : (∫ x : ℝ, x ∂μ) = 0 := integral_id_gaussianReal
  have hX2 : (∫ x : ℝ, x ^ 2 ∂μ) = v := by
    simpa only [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal,
      sub_zero] using (variance_fun_id_gaussianReal (μ := 0) (v := v))
  have hA : MemLp (fun x ↦ E x - 1) 2 μ := hE.sub (memLp_const 1)
  refine ⟨hA.sub hZ, ?_, ?_⟩
  · change ∫ x, (E x - 1 - σ * x) ∂μ = 0
    rw [integral_sub (hA.integrable (by norm_num)) (hZ.integrable (by norm_num)),
      integral_sub (hE.integrable (by norm_num)) (integrable_const _), h1, integral_const_mul, h0]
    simp
  · have hA2 : (∫ x, (E x - 1) ^ 2 ∂μ) = Real.exp (σ ^ 2 * v) - 1 := by
      simp_rw [show ∀ x, (E x - 1) ^ 2 = E x ^ 2 - 2 * E x + 1 from fun x ↦ by ring]
      have hE1 : Integrable (fun x ↦ 2 * E x) μ := (hE.integrable (by norm_num)).const_mul 2
      have hsub : Integrable (fun x ↦ E x ^ 2 - 2 * E x) μ := hE2.sub hE1
      rw [integral_add hsub (integrable_const _), integral_sub hE2 hE1, h2, integral_const_mul, h1]
      simp [μ]
      ring
    have hAZ : (∫ x, (E x - 1) * (σ * x) ∂μ) = σ ^ 2 * v := by
      simp_rw [show ∀ x : ℝ, (E x - 1) * (σ * x) = σ * (x * E x - x) from fun x ↦ by ring]
      have hp : Integrable (fun x ↦ x * E x) μ := hX.integrable_mul hE
      rw [integral_const_mul, integral_sub hp (hX.integrable (by norm_num)), h3, h0]
      ring
    change ∫ x, (E x - 1 - σ * x) ^ 2 ∂μ = _
    simp_rw [show ∀ x : ℝ, (E x - 1 - σ * x) ^ 2 =
      (E x - 1) ^ 2 + (σ * x) ^ 2 - 2 * ((E x - 1) * (σ * x)) from fun x ↦ by ring]
    have hadd : Integrable (fun x ↦ (E x - 1) ^ 2 + (σ * x) ^ 2) μ :=
      hA.integrable_sq.add hZ.integrable_sq
    have hmul : Integrable (fun x ↦ 2 * ((E x - 1) * (σ * x))) μ :=
      (hA.integrable_mul hZ).const_mul 2
    rw [integral_sub hadd hmul, integral_add hA.integrable_sq hZ.integrable_sq,
      hA2, integral_const_mul, hAZ]
    simp_rw [mul_pow]
    rw [integral_const_mul, hX2]
    ring

private noncomputable def grid (t : ℝ≥0) (n k : ℕ) : ℝ≥0 := t * k / n

private theorem grid_mono (t : ℝ≥0) (n : ℕ) : Monotone (grid t n) := by
  intro a b hab
  unfold grid
  gcongr

private theorem grid_step (t : ℝ≥0) (n k : ℕ) :
    (grid t n (k+1) : ℝ) - grid t n k = (t : ℝ) / n := by
  push_cast [grid]
  ring

private theorem grid_cell (t u : ℝ≥0) {n : ℕ} (hn : n ≠ 0) (hu : u ∈ Ioc 0 t) :
    ∃ i : Fin n, u ∈ Ioc (grid t n i) (grid t n ((i : ℕ)+1)) := by
  have hu' : u ∈ Ioc (grid t n 0) (grid t n n) := by simpa [grid, hn] using hu
  have h := Ioc_subset_biUnion_Ioc n (grid t n) hu'
  simp only [mem_iUnion, Finset.mem_range] at h
  obtain ⟨k, hk, hku⟩ := h
  exact ⟨⟨k, hk⟩, hku⟩

private theorem brownian_remainder (hW : IsPreBrownianReal W P) (σ : ℝ)
    (t : ℝ≥0) (n k : ℕ) :
    let R := fun ω ↦ exponentialRemainder σ (t/n)
      (W (grid t n (k+1)) ω - W (grid t n k) ω)
    MemLp R 2 P ∧ (∫ ω, R ω ∂P) = 0 ∧
      (∫ ω, R ω ^ 2 ∂P) = Real.exp (σ ^ 2 * ((t : ℝ)/n)) - 1 - σ ^ 2 * ((t : ℝ)/n) := by
  dsimp only
  have h := hW.hasLaw_sub (grid t n (k+1)) (grid t n k)
  have hv : nndist (grid t n (k+1) : ℝ) (grid t n k : ℝ) = t/n := by
    apply NNReal.coe_injective
    rw [coe_nndist, Real.dist_eq, grid_step, abs_of_nonneg (by positivity), NNReal.coe_div,
      NNReal.coe_natCast]
  change HasLaw (fun ω ↦ W (grid t n (k+1)) ω - W (grid t n k) ω)
    (gaussianReal 0 (nndist (grid t n (k+1) : ℝ) (grid t n k : ℝ))) P at h
  rw [hv] at h
  obtain ⟨hm, h0, h2⟩ := gaussian_remainder σ (t/n)
  refine ⟨h.memLp_comp hm, ?_, ?_⟩
  · exact (h.integral_comp (f := exponentialRemainder σ (t/n)) (by
      unfold exponentialRemainder; fun_prop)).trans h0
  · exact (h.integral_comp (f := fun x ↦ exponentialRemainder σ (t/n) x ^ 2) (by
      unfold exponentialRemainder; fun_prop)).trans h2

private noncomputable def clip (m : ℕ) (x : ℝ) : ℝ := max (-(m : ℝ)) (min m x)

private theorem clip_continuous (m : ℕ) : Continuous (clip m) := by
  unfold clip
  fun_prop

private theorem abs_clip_le (m : ℕ) (x : ℝ) : |clip m x| ≤ m := by
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) m]) (min_le_left _ _)

private theorem clip_eq_self {m : ℕ} {x : ℝ} (h : |x| ≤ m) : clip m x = x := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  simp [clip, min_eq_right h₂, max_eq_right h₁]

private theorem abs_clip_sub_le (m : ℕ) (x : ℝ) : |clip m x - x| ≤ |x| := by
  by_cases h : |x| ≤ m
  · simp [clip_eq_self h]
  rcases lt_or_ge x 0 with hx | hx
  · have h' : x ≤ -(m : ℝ) := by rw [abs_of_neg hx] at h; linarith
    rw [clip, min_eq_right (by linarith), max_eq_left h',
      abs_of_nonneg (by linarith), abs_of_neg hx]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  · have h' : (m : ℝ) ≤ x := by
      rw [abs_of_nonneg hx, not_le] at h
      exact h.le
    rw [clip, min_eq_left h', max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) m]),
      abs_of_nonpos (by linarith),
      abs_of_nonneg hx]
    linarith [Nat.cast_nonneg (α := ℝ) m]

private theorem integrand_dominated [IsFiniteMeasure P] {X : ℕ → ℝ≥0 → Ω → ℝ}
    {Y : ℝ≥0 → Ω → ℝ} {t : ℝ≥0}
    (hX : ∀ n, Measurable fun p : ℝ × Ω ↦ X n p.1.toNNReal p.2)
    (hY : Measurable fun p : ℝ × Ω ↦ Y p.1.toNNReal p.2)
    (g : Ω → ℝ → ℝ≥0∞) (hgm : Measurable (Function.uncurry g))
    (hg : (∫⁻ ω, (∫⁻ u in Ioc (0 : ℝ) t, g ω u) ∂P) ≠ ⊤)
    (hbd : ∀ n ω u, u ∈ Ioc (0 : ℝ) t →
      ‖X n u.toNNReal ω - Y u.toNNReal ω‖ₑ ^ 2 ≤ g ω u)
    (hlim : ∀ ω u, u ∈ Ioc (0 : ℝ) t →
      Tendsto (fun n ↦ X n u.toNNReal ω) atTop (𝓝 (Y u.toNNReal ω))) :
    Tendsto (fun n ↦ integrandDist P (X n) Y t) atTop (𝓝 0) := by
  let ν := volume.restrict (Ioc (0 : ℝ) t)
  let Q := P.prod ν
  let a (n : ℕ) (p : Ω × ℝ) := ‖X n p.2.toNNReal p.1 - Y p.2.toNNReal p.1‖ₑ ^ 2
  have ha (n : ℕ) : Measurable (a n) :=
    (((hX n).sub hY).comp measurable_swap).eNorm.pow_const 2
  have hdist (n : ℕ) : integrandDist P (X n) Y t = ∫⁻ p, a n p ∂Q :=
    (lintegral_prod _ (ha n).aemeasurable).symm
  have hgood : ∀ᵐ p ∂Q, p.2 ∈ Ioc (0 : ℝ) t :=
    (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioc)).2
      (ae_of_all _ fun _ ↦ ae_restrict_mem measurableSet_Ioc)
  simp_rw [hdist]
  have hd := tendsto_lintegral_of_dominated_convergence (μ := Q)
    (f := fun _ ↦ 0) (Function.uncurry g) ha (fun n ↦ hgood.mono fun p hp ↦ hbd n p.1 p.2 hp)
    (by rwa [lintegral_prod _ hgm.aemeasurable])
    (hgood.mono fun p hp ↦ by
      have h := (continuous_eNorm.tendsto _).comp
        ((hlim p.1 p.2 hp).sub_const (Y p.2.toNNReal p.1))
      simpa [a, Function.comp_def] using ENNReal.Tendsto.pow (n := 2) h)
  simpa using hd

private noncomputable def clippedStep {H : ℝ≥0 → Ω → ℝ} (hH : Adapted F H)
    (m : ℕ) (t : ℝ≥0) (n : ℕ) : ElementaryIntegrand F :=
  ElementaryIntegrand.leftPoint F hH (clip_continuous m).measurable (abs_clip_le m) t n

private theorem step_approximation [IsFiniteMeasure P] {H : ℝ≥0 → Ω → ℝ}
    (hH : IsProgressive F H) (hc : ∀ ω, Continuous (H · ω)) (t : ℝ≥0)
    (m : ℕ) :
    Tendsto (fun n ↦ integrandDist P (clippedStep hH.adapted m t (n+1)).toProcess
      (fun u ω ↦ clip m (H u ω)) t) atTop (𝓝 0) := by
  let A : ℝ≥0 → Ω → ℝ := fun u ω ↦ clip m (H u ω)
  have hA := (clip_continuous m).measurable.comp (IsProgressive.measurable_toNNReal hH)
  let e : ℝ≥0∞ := ‖(2 * (m : ℝ) : ℝ)‖ₑ ^ 2
  apply integrand_dominated (fun n ↦ (clippedStep hH.adapted m t (n+1)).measurable_toProcess)
    hA (fun _ _ ↦ e) measurable_const
  · simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      ENNReal.ofReal_coe_nnreal]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by dsimp [e]; finiteness) (by simp))
      (measure_ne_top _ _)
  · intro n ω u hu
    have hu' : u.toNNReal ∈ Ioc 0 t :=
      ⟨Real.toNNReal_pos.2 hu.1, Real.toNNReal_le_iff_le_coe.2 hu.2⟩
    obtain ⟨i, hi⟩ := grid_cell t u.toNNReal (Nat.succ_ne_zero n) hu'
    let K := clippedStep hH.adapted m t (n+1)
    have hi' : u.toNNReal ∈ Ioc (K.time i.castSucc) (K.time i.succ) := hi
    rw [K.toProcess_eq_of_mem hi' ω]
    have he : |K.coeff i ω - A u.toNNReal ω| ≤ 2 * (m : ℝ) :=
      (abs_sub _ _).trans (by
        have h₁ : |K.coeff i ω| ≤ m := K.abs_coeff_le i ω
        simpa only [two_mul] using add_le_add h₁ (abs_clip_le m (H u.toNNReal ω)))
    simp only [e, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (show (0 : ℝ) ≤ 2 * m by positivity)]
    exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal he) 2
  · intro ω u hu
    have hu' : u.toNNReal ∈ Ioc 0 t :=
      ⟨Real.toNNReal_pos.2 hu.1, Real.toNNReal_le_iff_le_coe.2 hu.2⟩
    choose i hi using (fun n : ℕ ↦ grid_cell t u.toNNReal (Nat.succ_ne_zero n) hu')
    have hdist (n : ℕ) : dist (grid t (n+1) (i n)) u.toNNReal ≤ (t : ℝ) / (n+1) := by
      have h₁ : (grid t (n+1) (i n) : ℝ) ≤ u.toNNReal := (hi n).1.le
      have h₂ : (u.toNNReal : ℝ) ≤ grid t (n+1) ((i n : ℕ)+1) := (hi n).2
      change |(grid t (n+1) (i n) : ℝ) - u.toNNReal| ≤ _
      rw [abs_of_nonpos (sub_nonpos.2 h₁)]
      have hstep := grid_step t (n+1) (i n)
      push_cast at hstep
      linarith
    have hgrid : Tendsto (fun n ↦ grid t (n+1) (i n)) atTop (𝓝 u.toNNReal) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have hmesh := (tendsto_const_div_atTop_nhds_zero_nat (t : ℝ)).comp (tendsto_add_atTop_nat 1)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using hmesh)
        (fun _ ↦ dist_nonneg) hdist
    refine (((clip_continuous m).comp (hc ω)).tendsto _ |>.comp hgrid).congr fun n ↦ ?_
    exact ((clippedStep hH.adapted m t (n+1)).toProcess_eq_of_mem (hi n) ω).symm

private theorem choose_steps [IsFiniteMeasure P] {H : ℝ≥0 → Ω → ℝ}
    (hH : IsProgressive F H) (hc : ∀ ω, Continuous (H · ω)) (t : ℝ≥0)
    (hfin : integrandDist P H (fun _ _ ↦ 0) t ≠ ⊤) :
    ∃ N : ℕ → ℕ, (∀ m, m ≤ N m) ∧
      Tendsto (fun m ↦ integrandDist P (clippedStep hH.adapted m t (N m+1)).toProcess H t)
        atTop (𝓝 0) := by
  let A (m : ℕ) (u : ℝ≥0) (ω : Ω) := clip m (H u ω)
  have hH' := IsProgressive.measurable_toNNReal hH
  have hA (m : ℕ) := (clip_continuous m).measurable.comp hH'
  have hlim : Tendsto (fun m ↦ integrandDist P (A m) H t) atTop (𝓝 0) := by
    apply integrand_dominated hA hH' (fun ω u ↦ ‖H u.toNNReal ω‖ₑ ^ 2)
      ((hH'.comp measurable_swap).eNorm.pow_const 2) (by simpa [integrandDist] using hfin)
    · intro m ω u _
      simp only [A, Real.eNorm_eq_ofReal_abs]
      exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (abs_clip_sub_le m _)) 2
    · intro ω u _
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨m, hm⟩ := exists_nat_gt |H u.toNNReal ω|
      filter_upwards [eventually_ge_atTop m] with n hn
      exact (clip_eq_self (hm.le.trans (by exact_mod_cast hn))).symm
  have hex (m : ℕ) : ∃ n ≥ m, integrandDist P (clippedStep hH.adapted m t (n+1)).toProcess
      (A m) t < ((m+1 : ℕ) : ℝ≥0∞)⁻¹ := by
    have hpos : 0 < ((m+1 : ℕ) : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.2 (by finiteness)
    exact ((eventually_ge_atTop m).and
      ((step_approximation hH hc t m).eventually (gt_mem_nhds hpos))).exists
  choose N hN he using hex
  refine ⟨N, hN, ?_⟩
  have hzero : Tendsto (fun n : ℕ ↦ ((n+1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have hb := (ENNReal.Tendsto.const_mul hzero (a := 2) (Or.inr (by norm_num))).add
    (ENNReal.Tendsto.const_mul hlim (a := 2) (Or.inr (by norm_num)))
  simp only [mul_zero, zero_add] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun _ ↦ bot_le) fun m ↦ ?_
  have hf := integrandDist_le (P := P) (Z := A m)
    (clippedStep hH.adapted m t (N m+1)).measurable_toProcess hH' (hA m) t
  have heq : integrandDist P H (A m) t = integrandDist P (A m) H t := by
    simp_rw [integrandDist, eNorm_sub_rev]
  rw [heq] at hf
  exact hf.trans (by gcongr; exact (he m).le)

private theorem past_indep_increment (hInd : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance) (F s) P)
    {a b : ℝ≥0} (hab : a ≤ b) {X : Ω → ℝ} (hX : Measurable[F a] X)
    {g : ℝ → ℝ} (hg : Measurable g) :
    IndepFun X (fun ω ↦ g (W b ω - W a ω)) P := by
  apply (IndepFun_iff_Indep _ _ _).2
  exact indep_of_indep_of_le (hInd a b hab).symm hX.comap_le
    (hg.comp (comap_measurable _)).comap_le

private theorem orthogonal_sum_bound (U : ℕ → Ω → ℝ) (hU : ∀ k, MemLp (U k) 2 P)
    (A : ℝ) (hd : ∀ k, ∫ ω, U k ω ^ 2 ∂P ≤ A)
    (hc : ∀ j k, j < k → ∫ ω, U j ω * U k ω ∂P = 0) (m : ℕ) :
    ∫ ω, (∑ k ∈ Finset.range m, U k ω) ^ 2 ∂P ≤ m * A := by
  have hS (n : ℕ) : MemLp (fun ω ↦ ∑ k ∈ Finset.range n, U k ω) 2 P :=
    memLp_finsetSum _ (fun k _ ↦ hU k)
  induction m with
  | zero => simp
  | succ m ih =>
    have hcross : (∫ ω, (∑ k ∈ Finset.range m, U k ω) * U m ω ∂P) = 0 := by
      simp_rw [Finset.sum_mul]
      rw [integral_finsetSum _ (fun k _ ↦ ?_)]
      · exact Finset.sum_eq_zero fun k hk ↦ hc k m (Finset.mem_range.1 hk)
      · exact (hU k).integrable_mul (hU m)
    simp_rw [Finset.sum_range_succ, add_sq]
    have hi : Integrable (fun ω ↦ (∑ k ∈ Finset.range m, U k ω) * U m ω) P :=
      (hS m).integrable_mul (hU m)
    have h₂ : Integrable (fun ω ↦ 2 * (∑ k ∈ Finset.range m, U k ω) * U m ω) P := by
      simpa only [mul_assoc] using hi.const_mul 2
    have h₃ : Integrable (fun ω ↦ (∑ k ∈ Finset.range m, U k ω) ^ 2 +
        (2 * ∑ k ∈ Finset.range m, U k ω) * U m ω) P := (hS m).integrable_sq.add h₂
    rw [integral_add h₃ (hU m).integrable_sq, integral_add (hS m).integrable_sq h₂]
    simp_rw [mul_assoc]
    rw [integral_const_mul, hcross]
    push_cast
    linarith [hd m]

private theorem remainder_convergence [IsProbabilityMeasure P] (hW : IsPreBrownianReal W P)
    (hWF : Adapted F W)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance) (F s) P)
    {C : ℝ≥0 → Ω → ℝ} (hC : Adapted F C) (t : ℝ≥0) (ht : 0 < t) (M : ℝ)
    (hm : ∀ u ≤ t, MemLp (C u) 2 P)
    (hM : ∀ u ≤ t, (∫ ω, C u ω ^ 2 ∂P) ≤ M) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ ∑ k ∈ Finset.range (n+1),
      C (grid t (n+1) k) ω * exponentialRemainder σ (t / ((n+1 : ℕ) : ℝ≥0))
        (W (grid t (n+1) (k+1)) ω - W (grid t (n+1) k) ω)) 2 P) atTop (𝓝 0) := by
  let q (x : ℝ) := Real.exp (σ ^ 2 * x) - 1 - σ ^ 2 * x
  have hq (x : ℝ) : 0 ≤ q x := by dsimp [q]; linarith [Real.add_one_le_exp (σ ^ 2 * x)]
  let E (n : ℕ) := fun ω ↦ ∑ k ∈ Finset.range n,
    C (grid t n k) ω * exponentialRemainder σ (t/n) (W (grid t n (k+1)) ω - W (grid t n k) ω)
  have hEm (n : ℕ) : MemLp (E n) 2 P ∧ (∫ ω, E n ω ^ 2 ∂P) ≤ n * (M * q (t/n)) := by
    -- Clamping lets the same moment bound apply even to indices outside the sum.
    let a (k : ℕ) := min t (grid t n k)
    let R (k : ℕ) (ω : Ω) := exponentialRemainder σ (t/n)
      (W (grid t n (k+1)) ω - W (grid t n k) ω)
    let U (k : ℕ) (ω : Ω) := C (a k) ω * R k ω
    have hR (k : ℕ) : Measurable[F (grid t n (k+1))] (R k) := by
      have h₁ := hWF (grid t n (k+1))
      have h₀ := (hWF (grid t n k)).mono (F.mono (grid_mono t n (Nat.le_succ k))) le_rfl
      have hexp : Measurable (exponentialRemainder σ (t/n)) := by
        unfold exponentialRemainder
        fun_prop
      exact hexp.comp (h₁.sub h₀)
    have hA (k : ℕ) : Measurable[F (grid t n k)] (C (a k)) :=
      (hC (a k)).mono (F.mono (min_le_right _ _)) le_rfl
    have hCg (k : ℕ) : Measurable (C (a k)) := (hA k).mono (F.le _) le_rfl
    have hRg (k : ℕ) : Measurable (R k) := (hR k).mono (F.le _) le_rfl
    have hp {k : ℕ} {X : Ω → ℝ} (hX : Measurable[F (grid t n k)] X) {g : ℝ → ℝ}
        (hg : Measurable g) : IndepFun X (fun ω ↦ g (R k ω)) P :=
      past_indep_increment hInd (grid_mono t n (Nat.le_succ k)) hX
        (hg.comp (show Measurable (exponentialRemainder σ (t/n)) from by
          unfold exponentialRemainder
          fun_prop))
    have hI (k : ℕ) := hp ((hA k).pow_const 2) (g := fun x : ℝ ↦ x ^ 2) (by fun_prop)
    have hU (k : ℕ) : MemLp (U k) 2 P := by
      apply (memLp_two_iff_integrable_sq ((hCg k).mul (hRg k)).aestronglyMeasurable).2
      have hh := (hI k).integrable_mul (hm (a k) (min_le_left _ _)).integrable_sq
        (brownian_remainder hW σ t n k).1.integrable_sq
      convert hh using 1
      funext ω
      exact mul_pow _ _ _
    have hd (k : ℕ) : (∫ ω, U k ω ^ 2 ∂P) ≤ M * q (t/n) := by
      simp only [U, mul_pow]
      rw [(hI k).integral_fun_mul_eq_mul_integral ((hCg k).pow_const 2).aestronglyMeasurable
        ((hRg k).pow_const 2).aestronglyMeasurable, (brownian_remainder hW σ t n k).2.2]
      exact mul_le_mul_of_nonneg_right (hM (a k) (min_le_left _ _)) (hq _)
    have hc (j k : ℕ) (hjk : j < k) : (∫ ω, U j ω * U k ω ∂P) = 0 := by
      have hUj : Measurable[F (grid t n (j+1))] (U j) :=
        ((hA j).mono (F.mono (grid_mono t n (Nat.le_succ j))) le_rfl).mul (hR j)
      have hknown := (hUj.mono (F.mono (grid_mono t n hjk)) le_rfl).mul (hA k)
      change (∫ ω, U j ω * (C (a k) ω * R k ω) ∂P) = 0
      simp only [← mul_assoc]
      have hi : IndepFun (fun ω ↦ U j ω * C (a k) ω) (R k) P := hp hknown measurable_id
      rw [hi.integral_fun_mul_eq_mul_integral
        (hknown.mono (F.le _) le_rfl).aestronglyMeasurable (hRg k).aestronglyMeasurable]
      have hz : (∫ ω, R k ω ∂P) = 0 := (brownian_remainder hW σ t n k).2.1
      rw [hz, mul_zero]
    have heq : E n = fun ω ↦ ∑ k ∈ Finset.range n, U k ω := by
      funext ω
      apply Finset.sum_congr rfl
      intro k hk
      have hle : grid t n k ≤ t :=
        ElementaryIntegrand.mul_natCast_div_le_self (Finset.mem_range.1 hk).le
      simp [U, a, min_eq_right hle, R]
    rw [heq]
    exact ⟨memLp_finsetSum _ (fun k _ ↦ hU k), orthogonal_sum_bound U hU _ hd hc n⟩
  have hmesh : Tendsto (fun n : ℕ ↦ (t : ℝ) / (n+1)) atTop (𝓝[≠] 0) := by
    apply tendsto_inf.2
    refine ⟨?_, ?_⟩
    · simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        (tendsto_const_div_atTop_nhds_zero_nat (t : ℝ)).comp (tendsto_add_atTop_nat 1)
    · exact tendsto_principal.2 (Eventually.of_forall fun n ↦
        div_ne_zero (by exact_mod_cast ht.ne') (by positivity))
  have hd : HasDerivAt q 0 0 := by
    have he := ((hasDerivAt_id (0 : ℝ)).const_mul (σ ^ 2)).exp
    convert (he.sub_const 1).sub ((hasDerivAt_id (0 : ℝ)).const_mul (σ ^ 2)) using 1
    · rfl
    · simp
  have hl := hd.tendsto_slope_zero.comp hmesh
  have hlim : Tendsto (fun n : ℕ ↦ (n+1 : ℝ) * (M * q ((t : ℝ)/(n+1)))) atTop (𝓝 0) := by
    have hs := hl.const_mul ((t : ℝ) * M)
    rw [mul_zero] at hs
    refine hs.congr fun n ↦ ?_
    simp only [Function.comp_apply, zero_add, q, mul_zero, Real.exp_zero, sub_self, sub_zero,
      smul_eq_mul]
    field_simp [show (t : ℝ) ≠ 0 by exact_mod_cast ht.ne']
  have hlp (n : ℕ) : eLpNorm (E (n+1)) 2 P =
      ENNReal.ofReal (Real.sqrt (∫ ω, E (n+1) ω ^ 2 ∂P)) := by
    rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) (hEm (n+1)).1]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs,
      Real.sqrt_eq_rpow, one_div]
  have hb := ENNReal.tendsto_ofReal ((Real.continuous_sqrt.tendsto 0).comp hlim)
  simp only [Real.sqrt_zero, ENNReal.ofReal_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun _ ↦ bot_le) fun n ↦ ?_
  rw [hlp]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (by exact_mod_cast (hEm (n+1)).2))

private theorem grid_coe (t : ℝ≥0) (n k : ℕ) :
    (grid t n k : ℝ) = (t : ℝ) * k / n := by
  push_cast [grid]
  rfl

private theorem grid_left_sum {H : ℝ≥0 → Ω → ℝ} (hH : Adapted F H)
    (m : ℕ) (t : ℝ≥0) (n : ℕ) (ω : Ω) :
    (clippedStep hH m t n).itoIntegral W t ω = ∑ k ∈ Finset.range n,
      clip m (H (grid t n k) ω) * (W (grid t n (k+1)) ω - W (grid t n k) ω) := by
  refine (Fin.sum_univ_eq_sum_range (fun k ↦ clip m (H (grid t n k) ω) *
    (W (min (grid t n (k+1)) t) ω - W (min (grid t n k) t) ω)) n).trans ?_
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have h₁ : grid t n (k+1) ≤ t :=
    ElementaryIntegrand.mul_natCast_div_le_self (Finset.mem_range.1 hk)
  have h₀ : grid t n k ≤ t :=
    ElementaryIntegrand.mul_natCast_div_le_self (Finset.mem_range.1 hk).le
  rw [min_eq_left h₁, min_eq_left h₀]

private theorem path_propagator_sums (hWc : ∀ ω, Continuous (W · ω)) (hf : Continuous f)
    (t : ℝ≥0) (ω : Ω) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, multPath σ η c₀ f W (grid t n k) ω *
      (propagator σ η W (grid t n k) (grid t n (k+1)) ω - 1)) atTop
      (𝓝 (multPath σ η c₀ f W t ω - c₀ - ∫ u in (0 : ℝ)..t, f u)) := by
  let p (u : ℝ) := propagator σ η W 0 u.toNNReal ω
  have hp : Continuous p := by
    have hw := (hWc ω).comp continuous_real_toNNReal
    unfold p propagator
    fun_prop
  let g (u : ℝ) := f u / p u
  have hg : Continuous g := hf.div hp fun _ ↦ (Real.exp_pos _).ne'
  let A (u : ℝ) := c₀ + ∫ v in (0 : ℝ)..u, g v
  have hA (u : ℝ) : HasDerivAt A (g u) u :=
    ((hg.integral_hasStrictDerivAt 0 u).hasDerivAt).const_add _
  have hder : deriv A = g := funext fun u ↦ (hA u).deriv
  have hAd : ContDiff ℝ 1 A := contDiff_one_iff_deriv.2 ⟨fun u ↦ (hA u).differentiableAt,
    hder ▸ hg⟩
  have hm (u : ℝ≥0) : A u * p u = multPath σ η c₀ f W u ω := by
    rw [propagator_factor]
    simp [A, p, g, mul_comm]
  have hf' : (fun u ↦ deriv A u * p u) = f := by
    funext u
    rw [hder]
    exact div_mul_cancel₀ _ (Real.exp_pos _).ne'
  have h := tendsto_sum_mul_sub_uniform hAd hp t.coe_nonneg
  have hbase : A 0 * p 0 = c₀ := by simp [A, p, propagator]
  rw [hm, hbase, hf'] at h
  refine h.congr fun n ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  let a := grid t n k
  let b := grid t n (k+1)
  have hgb : (t : ℝ) * ((k : ℝ) + 1) / n = (b : ℝ) := by
    simp only [b, grid_coe, Nat.cast_add, Nat.cast_one]
  rw [hgb, ← grid_coe, ← hm]
  have he : propagator σ η W a b ω * p a = p b := by
    simp only [p, Real.toNNReal_coe, propagator, ← Real.exp_add]
    congr 1
    ring
  change A a * (p b - p a) = A a * p a * (propagator σ η W a b ω - 1)
  rw [mul_sub, mul_sub, mul_one, mul_assoc, mul_comm (p a), he]

private theorem explicit_equation [IsProbabilityMeasure P] (hW : IsBrownianReal W P)
    (hWc : ∀ ω, Continuous (W · ω)) (hWF : Adapted F W)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance) (F s) P)
    (hf : Continuous f) (hf0 : ∀ u, 0 ≤ u → 0 ≤ f u) (hc₀ : 0 ≤ c₀) (t : ℝ≥0) :
    multPath σ η c₀ f W t =ᵐ[P] fun ω ↦ c₀ +
      (∫ u in (0 : ℝ)..t, f u - η * multPath σ η c₀ f W u.toNNReal ω) +
      itoIntegral P F W (fun u ω' ↦ σ * multPath σ η c₀ f W u ω') t ω := by
  by_cases ht : t = 0
  · subst t
    filter_upwards [ito_zero_time hW hWF hInd
      (fun u ω ↦ σ * multPath σ η c₀ f W u ω)] with ω hw
    change itoIntegral P F W _ _ ω = 0 at hw
    simp [multPath_zero, hw]
  have ht' : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht)
  let C := multPath σ η c₀ f W
  let H : ℝ≥0 → Ω → ℝ := fun u ω ↦ σ * C u ω
  have hC : IsProgressive F C := (multPath_regular hWc hWF hf).1
  have hCc : ∀ ω, Continuous (C · ω) := (multPath_regular hWc hWF hf).2
  have hH : IsProgressive F H := (isProgressive_const F σ).mul hC
  have hHc (ω : Ω) : Continuous (H · ω) := continuous_const.mul (hCc ω)
  have hCe := multPath_energy (σ := σ) (η := η) hW hWc hWF hf hf0 hc₀ t
  have hHe : integrandDist P H (fun _ _ ↦ 0) t ≠ ⊤ := by
    have he := energy_scale (P := P) σ C (fun _ _ ↦ 0) t
    simp only [mul_zero] at he
    rw [show H = fun u ω ↦ σ * C u ω from rfl, he]
    exact ENNReal.mul_ne_top (by finiteness) hCe
  obtain ⟨N, hN, hK⟩ := choose_steps hH hHc t hHe
  let K (n : ℕ) := clippedStep hH.adapted n t (N n+1)
  let I := itoIntegral P F W H t
  have hKi : Tendsto (fun n ↦ eLpNorm ((K n).itoIntegral W t - I) 2 P) atTop (𝓝 0) := by
    have hl := tendsto_toL2_itoIntegral hW.toIsPreBrownianReal hWF hInd
      (measurable_restrictIoc (IsProgressive.measurable_toNNReal hH) t) hK
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hl
    refine hl.congr fun n ↦ eLpNorm_congr_ae ?_
    have hm := (K n).memLp_itoIntegral hW.toIsPreBrownianReal t
    change (fun ω ↦ (toL2 P ((K n).itoIntegral W t) : Ω → ℝ) ω -
      (itoIntegralL2 P F W H t : Ω → ℝ) ω) =ᵐ[P] ((K n).itoIntegral W t - I)
    simp only [toL2, hm, ↓reduceDIte]
    filter_upwards [hm.coeFn_toLp, itoIntegral_ae_eq P F W H t] with ω h₁ h₂
    simp only [Pi.sub_apply, h₁, ← h₂, I]
  -- Take an almost surely convergent subsequence of the elementary Itô integrals.
  obtain ⟨j, hj, hjω⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hKi).exists_seq_tendsto_ae
  have hWm (u : ℝ≥0) : Measurable (W u) := (hWF u).mono (F.le u) le_rfl
  let v (u : ℝ) := multVariance σ η c₀ f u + meanCurve η c₀ f u ^ 2
  have hv : Continuous v := continuous_iff_continuousAt.2
    fun u ↦ ((multSecondMoment_ode hf σ η c₀).2.1 u).continuousAt
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (t : ℝ))).bddAbove_image hv.continuousOn
  have hm u := (variance_multPath (σ := σ) (η := η) hW.toIsPreBrownianReal
    hWm hWc hf hf0 hc₀ u).1
  have hM' (u : ℝ≥0) (hu : u ≤ t) : (∫ ω, C u ω ^ 2 ∂P) ≤ M := by
    have he := multPath_lintegral_sq (σ := σ) (η := η) hW hWm hWc hf hf0 hc₀ u
    simp only [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs] at he
    rw [← ofReal_integral_eq_lintegral_ofReal (hm u).integrable_sq
      (ae_of_all _ fun _ ↦ sq_nonneg _)] at he
    have hnonneg : 0 ≤ M := (show 0 ≤ v 0 by
      rw [show v 0 = c₀ ^ 2 from (multSecondMoment_ode hf σ η c₀).1]
      positivity).trans (hM ⟨0, ⟨le_rfl, t.coe_nonneg⟩, rfl⟩)
    have hb := ENNReal.ofReal_le_ofReal (hM ⟨(u : ℝ), ⟨u.coe_nonneg, by exact_mod_cast hu⟩, rfl⟩)
    rw [← he] at hb
    exact (ENNReal.ofReal_le_ofReal_iff hnonneg).1 hb
  let R (n : ℕ) (ω : Ω) := ∑ k ∈ Finset.range (n+1), C (grid t (n+1) k) ω *
    exponentialRemainder σ (t / ((n+1 : ℕ) : ℝ≥0)) (W (grid t (n+1) (k+1)) ω - W (grid t (n+1) k) ω)
  have hR : Tendsto (fun n ↦ eLpNorm (R n - 0) 2 P) atTop (𝓝 0) := by
    simpa only [sub_zero, R] using
      remainder_convergence (σ := σ) hW.toIsPreBrownianReal hWF hInd hC.adapted
        t ht' M (fun u _ ↦ hm u) hM'
  have hNj : Tendsto (N ∘ j) atTop atTop :=
    (tendsto_atTop_mono hN tendsto_id).comp hj.tendsto_atTop
  -- Refine that subsequence so the centered Gaussian remainders also converge almost surely.
  obtain ⟨l, hl, hlω⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    (hR.comp hNj)).exists_seq_tendsto_ae
  let m (n : ℕ) := j (l n)
  let n' (n : ℕ) := N (m n) + 1
  have hmt : Tendsto m atTop atTop := hj.tendsto_atTop.comp hl.tendsto_atTop
  have hn' : Tendsto n' atTop atTop :=
    (tendsto_add_atTop_nat 1).comp ((tendsto_atTop_mono hN tendsto_id).comp hmt)
  filter_upwards [hjω, hlω] with ω hIω hRω
  let S (n : ℕ) := ∑ k ∈ Finset.range n, H (grid t n k) ω *
    (W (grid t n (k+1)) ω - W (grid t n k) ω)
  have hS : Tendsto (fun n ↦ S (n' n)) atTop (𝓝 (I ω)) := by
    have hlim := hIω.comp hl.tendsto_atTop
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).bddAbove_image
      (hHc ω).abs.continuousOn
    obtain ⟨q, hq⟩ := exists_nat_gt B
    refine hlim.congr' ?_
    filter_upwards [hmt.eventually (eventually_ge_atTop q)] with n hqn
    change (K (m n)).itoIntegral W t ω = S (n' n)
    rw [show (K (m n)).itoIntegral W t ω = _ from grid_left_sum hH.adapted _ _ _ _]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkt : grid t (n' n) k ≤ t :=
      ElementaryIntegrand.mul_natCast_div_le_self (Finset.mem_range.1 hk).le
    have hB' := hB ⟨grid t (n' n) k, ⟨zero_le, hkt⟩, rfl⟩
    rw [clip_eq_self (hB'.trans (hq.le.trans (by exact_mod_cast hqn)))]
  let d (n : ℕ) := (t : ℝ) / (n' n : ℝ)
  let β (n : ℕ) := Real.exp (-η * d n)
  have hd0 : Tendsto d atTop (𝓝 0) := (tendsto_const_div_atTop_nhds_zero_nat _).comp hn'
  have hβ : Tendsto β atTop (𝓝 1) := by
    have he : Tendsto (fun n ↦ -η * d n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hd0.const_mul (-η)
    simpa only [β, Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp he
  have hquot : Tendsto (fun n ↦ (β n - 1) / d n) atTop (𝓝 (-η)) := by
    have hd : Tendsto d atTop (𝓝[≠] 0) := tendsto_inf.2 ⟨hd0, tendsto_principal.2
      (Eventually.of_forall fun n ↦ div_ne_zero (by exact_mod_cast ht) (by positivity))⟩
    have he := ((hasDerivAt_id (0 : ℝ)).const_mul (-η)).exp
    have he' : HasDerivAt (fun x : ℝ ↦ Real.exp (-η * x)) (-η) 0 := by simpa [id] using he
    simpa only [β, div_eq_inv_mul, Function.comp_def, zero_add, mul_zero, Real.exp_zero,
      smul_eq_mul] using he'.tendsto_slope_zero.comp hd
  have hD : Tendsto (fun n ↦ ∑ k ∈ Finset.range (n' n), C (grid t (n' n) k) ω * d n)
      atTop (𝓝 (∫ u in (0 : ℝ)..t, C u.toNNReal ω)) := by
    have hh := (tendsto_sum_riemann_uniform
      ((hCc ω).comp continuous_real_toNNReal) t.coe_nonneg).comp hn'
    simpa only [Function.comp_def, ← grid_coe, Real.toNNReal_coe, d] using hh
  have hsum := (path_propagator_sums (σ := σ) (η := η) (c₀ := c₀) hWc hf t ω).comp hn'
  have hadd := ((hβ.mul hS).add (hquot.mul hD)).add (hβ.mul hRω)
  have heq (n : ℕ) :
      β n * S (n' n) + (β n - 1) / d n *
        (∑ k ∈ Finset.range (n' n), C (grid t (n' n) k) ω * d n) +
      β n * R (N (m n)) ω =
      ∑ k ∈ Finset.range (n' n), C (grid t (n' n) k) ω *
        (propagator σ η W (grid t (n' n) k) (grid t (n' n) (k+1)) ω - 1) := by
    simp only [S, R, n', Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hP : propagator σ η W (grid t (n' n) k) (grid t (n' n) (k+1)) ω =
        β n * Real.exp (σ * (W (grid t (n' n) (k+1)) ω - W (grid t (n' n) k) ω) -
          σ ^ 2 * d n / 2) := by
      unfold propagator β
      rw [← Real.exp_add, grid_step]
      dsimp [d]
      congr 1
      ring
    rw [hP]
    have hdne : d n ≠ 0 := div_ne_zero (by exact_mod_cast ht) (by positivity)
    have hcancel (x : ℝ) : (β n - 1) / d n * (x * d n) = (β n - 1) * x := by
      rw [mul_comm x, ← mul_assoc, div_mul_cancel₀ _ hdne]
    rw [hcancel]
    simp only [exponentialRemainder, H, NNReal.coe_div, NNReal.coe_natCast, n', d]
    ring
  have he := tendsto_nhds_unique (hadd.congr heq) hsum
  simp only [one_mul, Pi.zero_apply, add_zero, I, H, C] at he
  have hg : Continuous fun u : ℝ ↦ η * C u.toNNReal ω :=
    continuous_const.mul ((hCc ω).comp continuous_real_toNNReal)
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  linarith

end Helpers

/-- **Well-posedness and explicit form of the multiplicative-noise biomarker SDE.** Let `W` be a
Brownian motion under the probability measure `P` (`IsBrownianReal`) with continuous paths,
adapted to the filtration `F`, with every increment `W t - W s`, `s ≤ t`, independent of `F s`.
Let `f` be continuous with `f t ≥ 0` for `t ≥ 0`, let `c₀ > 0`, and let `η` and `σ` be real.
Then the equation `dC = (f(t) - η C) dt + σ C dW`, `C 0 = c₀` (`IsSolutionFrom` with
`g y = σ y`, started at time `0`) has a solution; any two solutions agree almost surely at every
time; and every solution `C` satisfies, at every time `t`, almost surely
`C t = multPath σ η c₀ f W t` and `C t > 0`.

Source: P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics
to infer biomarker release", Bulletin of Mathematical Biology (2026),
<https://doi.org/10.1007/s11538-026-01665-9>, Theorem 3, Eq. (5), and Appendix B.1.1. -/
public theorem multiplicative_wellPosed {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hWc : ∀ ω, Continuous fun t ↦ W t ω) (hWF : Adapted F W)
    (hInd : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance) (F s) P)
    {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ t, 0 ≤ t → 0 ≤ f t) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (η σ : ℝ) :
    (∃ C, IsSolutionFrom P F W f η (fun y ↦ σ * y) 0 c₀ C) ∧
      (∀ C C', IsSolutionFrom P F W f η (fun y ↦ σ * y) 0 c₀ C →
        IsSolutionFrom P F W f η (fun y ↦ σ * y) 0 c₀ C' → ∀ t, C t =ᵐ[P] C' t) ∧
      ∀ C, IsSolutionFrom P F W f η (fun y ↦ σ * y) 0 c₀ C →
        ∀ t, C t =ᵐ[P] multPath σ η c₀ f W t ∧ ∀ᵐ ω ∂P, 0 < C t ω
    := by
  let C := multPath σ η c₀ f W
  have hregular : IsProgressive F C ∧ ∀ ω, Continuous (C · ω) := multPath_regular hWc hWF hf
  have hC : IsSolutionFrom P F W f η (fun y ↦ σ * y) 0 c₀ C := by
    refine ⟨hregular.1, ae_of_all _ hregular.2, ?_, ?_, ?_⟩
    · intro t
      have he := multPath_energy (σ := σ) (η := η) hW hWc hWF hf hf0 hc₀.le t
      apply isItoApproximable_of_isProgressive ((isProgressive_const F σ).mul hregular.1)
      have hscale := energy_scale (P := P) σ C (fun _ _ ↦ 0) t
      simp only [integrandDist, mul_zero, sub_zero] at hscale
      rw [hscale]
      exact ENNReal.mul_ne_top (by finiteness) (by simpa [integrandDist, C] using he)
    · intro t ht
      have ht0 : t = 0 := le_antisymm ht zero_le
      subst t
      exact ae_of_all _ multPath_zero
    · intro t _
      filter_upwards [explicit_equation (σ := σ) (η := η) hW hWc hWF hInd hf hf0 hc₀.le t,
        ito_zero_time hW hWF hInd (fun u ω ↦ σ * C u ω)] with ω h₁ h₂
      change itoIntegral P F W _ _ ω = 0 at h₂
      simpa only [NNReal.coe_zero, h₂, sub_zero] using h₁
  refine ⟨⟨C, hC⟩, fun _ _ ↦ unique_multiplicative hW hWF hInd hf, ?_⟩
  intro D hD t
  have he := unique_multiplicative hW hWF hInd hf hD hC t
  refine ⟨he, ?_⟩
  filter_upwards [he] with ω hω
  rw [hω]
  exact multPath_pos hc₀ hf0 t ω

end WantedExt.Biology.CancerGenomics.BiomarkerSheddingSDEWanted
