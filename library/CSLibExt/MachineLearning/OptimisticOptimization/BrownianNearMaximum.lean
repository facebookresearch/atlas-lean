/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Process.BrownianLastZero
public import MathlibExt.Probability.Process.BrownianStrongMarkovMapISupEqMapAbs
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import MathlibExt.Probability.Distributions.GaussianTail

/-!
# Rises and near-maximal times of a Brownian motion

Three bounds on a Brownian motion $W$ with maximum $M = \max_{0 \le s \le 1} W_s$, used to
optimize its path by evaluations: during a time $\delta$ the path rises by more than $\eta$ with
probability at most $e^{-\eta^2/(2\delta)}$; a fixed time $t \in (0, 1)$ is within $\eta$ of the
maximum with probability at most $(2/\pi)\eta^2/\sqrt{t(1 - t)}$; and the mean number of points
$k/n$ within $\eta$ of the maximum is at most $2 + (8\sqrt2/\pi) n \eta^2$.

## Statements

* `measure_rise_and_near_max_le`: the three bounds.

## References

* [J.-B. Grill, M. Valko and R. Munos, *Optimistic Optimization of a Brownian*, NeurIPS 2018
  (read: Sections 1 to 3 and their proofs)][grill2018optimistic]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Finset

namespace Cslib.MachineLearning.OptimisticOptimization

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-! ### Gaussian mass of an interval -/

-- `P(|N(0, v)| ≤ η) ≤ 2η / √(2πv)`: the density is at most `1 / √(2πv)`.
private theorem gaussianReal_abs_le_le {v : ℝ≥0} (hv : v ≠ 0) (η : ℝ) :
    gaussianReal 0 v {x | |x| ≤ η} ≤ ENNReal.ofReal (2 * η / √(2 * π * v)) := by
  rw [gaussianReal_apply 0 hv]
  have hset : {x : ℝ | |x| ≤ η} = Icc (-η) η := by
    ext x
    simp [abs_le]
  have hpdf : ∀ x, gaussianPDF 0 v x ≤ ENNReal.ofReal ((√(2 * π * v))⁻¹) := by
    intro x
    rw [gaussianPDF]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal_def]
    have : Real.exp (-(x - 0) ^ 2 / (2 * v)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ (x - 0) ^ 2 / (2 * (v : ℝ)) := by positivity
      linarith [neg_div (2 * (v : ℝ)) ((x - 0) ^ 2)]
    have h0 : 0 ≤ (√(2 * π * v))⁻¹ := by positivity
    calc (√(2 * π * v))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * v)) ≤ (√(2 * π * v))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left this h0
      _ = _ := mul_one _
  calc ∫⁻ x in {x | |x| ≤ η}, gaussianPDF 0 v x
      ≤ ∫⁻ _ in {x : ℝ | |x| ≤ η}, ENNReal.ofReal ((√(2 * π * v))⁻¹) := lintegral_mono hpdf
    _ = ENNReal.ofReal ((√(2 * π * v))⁻¹) * ENNReal.ofReal (2 * η) := by
        rw [setLIntegral_const, hset, Real.volume_Icc]
        ring_nf
    _ = ENNReal.ofReal (2 * η / √(2 * π * v)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

-- `P(|N(0, v)| > η) ≤ exp(-η² / (2v))`, from the standard Gaussian tail and symmetry.
private theorem gaussianReal_lt_abs_le {v : ℝ≥0} (hv : v ≠ 0) {η : ℝ} (hη : 0 ≤ η) :
    gaussianReal 0 v {x | η < |x|} ≤ ENNReal.ofReal (Real.exp (-η ^ 2 / (2 * v))) := by
  have hv0 : (0 : ℝ) < v := by positivity
  have hset : {x : ℝ | η < |x|} = Ioi η ∪ Iio (-η) := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_Ioi, mem_Iio, lt_abs]
    constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith
  have hsym : gaussianReal 0 v (Iio (-η)) = gaussianReal 0 v (Ioi η) := by
    have h := congrArg (fun m : Measure ℝ ↦ m (Iio (-η))) (gaussianReal_map_neg (μ := 0) (v := v))
    simp only [neg_zero] at h
    rw [← h, Measure.map_apply measurable_neg measurableSet_Iio]
    congr 1
    ext x
    simp
  have hscale : gaussianReal 0 v (Ioi η) = gaussianReal 0 1 (Ioi (η / √(v : ℝ))) := by
    have h : (gaussianReal 0 1).map (fun x ↦ √(v : ℝ) * x) = gaussianReal 0 v := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]
      congr 1
      exact Subtype.ext (Real.sq_sqrt v.2)
    rw [← h, Measure.map_apply (measurable_const_mul _) measurableSet_Ioi]
    congr 1
    ext x
    simp only [mem_preimage, mem_Ioi]
    rw [div_lt_iff₀' (Real.sqrt_pos.2 hv0)]
  have htail := gaussianReal_Ioi_le_half_exp (div_nonneg hη (Real.sqrt_nonneg (v : ℝ)))
  have he : (η / √(v : ℝ)) ^ 2 = η ^ 2 / v := by
    rw [div_pow, Real.sq_sqrt (NNReal.coe_nonneg v)]
  rw [he] at htail
  calc gaussianReal 0 v {x | η < |x|} ≤ gaussianReal 0 v (Ioi η) + gaussianReal 0 v (Iio (-η)) := by
        rw [hset]
        exact measure_union_le _ _
    _ = 2 * gaussianReal 0 1 (Ioi (η / √(v : ℝ))) := by
        rw [hsym, hscale, two_mul]
    _ ≤ 2 * ENNReal.ofReal (Real.exp (-(η ^ 2 / v) / 2) / 2) := by gcongr
    _ = ENNReal.ofReal (Real.exp (-η ^ 2 / (2 * v))) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        field_simp

/-! ### Suprema of continuous paths -/

-- The supremum of a continuous path over `[0, d]` is at most `η` exactly when every value is.
private theorem ciSup_le_iff_of_continuous {v : ℝ≥0 → ℝ} (hv : Continuous v) (d : ℝ≥0) (η : ℝ) :
    (⨆ r : Icc (0 : ℝ≥0) d, v r) ≤ η ↔ ∀ r ≤ d, v r ≤ η := by
  have hb := (isCompact_Icc.bddAbove_image hv.continuousOn : BddAbove (v '' Icc 0 d))
  have hf : BddAbove (range fun r : Icc (0 : ℝ≥0) d ↦ v r) :=
    hb.mono (by rintro _ ⟨r, rfl⟩; exact ⟨_, r.2, rfl⟩)
  have : Nonempty (Icc (0 : ℝ≥0) d) := ⟨⟨0, le_rfl, zero_le⟩⟩
  rw [ciSup_le_iff hf]
  exact ⟨fun h r hr ↦ h ⟨r, zero_le, hr⟩, fun h r ↦ h r r.2.2⟩

-- For a Brownian motion with measurable values and continuous paths, the probability that the
-- path stays below `η` on `[0, d]` is the Gaussian mass of `[-η, η]` with variance `d`.
private theorem measure_forall_le_eq (hB : IsBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω, Continuous (W · ω)) {d : ℝ≥0} (hd : 0 < d) (η : ℝ) :
    P {ω | ∀ r ≤ d, W r ω ≤ η} = gaussianReal 0 d {x | |x| ≤ η} := by
  obtain ⟨F, hF, hpeak⟩ := peak_factor d
  have hrepr : (fun ω ↦ ⨆ r : Icc (0 : ℝ≥0) d, W r ω) = fun ω ↦ F (fun r ↦ W r ω) :=
    funext fun ω ↦ (hpeak _ (hWc ω)).symm
  have hsm : Measurable (fun ω ↦ ⨆ r : Icc (0 : ℝ≥0) d, W r ω) := by
    rw [hrepr]
    exact hF.comp (Measurable.of_eval hWm)
  have hset : {ω | ∀ r ≤ d, W r ω ≤ η} = (fun ω ↦ ⨆ r : Icc (0 : ℝ≥0) d, W r ω) ⁻¹' Iic η := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, mem_Iic]
    exact (ciSup_le_iff_of_continuous (hWc ω) d η).symm
  have hmap := MathlibExt.Probability.BrownianStrongMarkovWanted.IsBrownianReal.map_iSup_eq_map_abs
    hB hWm hWc hd
  have habs : Measurable fun ω ↦ |W d ω| := continuous_abs.measurable.comp (hWm d)
  rw [hset, ← Measure.map_apply hsm measurableSet_Iic, hmap,
    Measure.map_apply habs measurableSet_Iic, ← (hB.hasLaw_eval d).map_eq,
    Measure.map_apply (hWm d) (measurableSet_le continuous_abs.measurable measurable_const)]
  rfl

-- The event that the path stays below `η` on `[0, d]` is measurable.
private theorem measurableSet_forall_le (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω, Continuous (W · ω)) (d : ℝ≥0) (η : ℝ) :
    MeasurableSet {ω | ∀ r ≤ d, W r ω ≤ η} := by
  obtain ⟨F, hF, hpeak⟩ := peak_factor d
  have hm : Measurable fun ω ↦ F (fun r ↦ W r ω) := hF.comp (Measurable.of_eval hWm)
  refine (hm (measurableSet_Iic (a := η))).congr (Set.ext fun ω ↦ ?_)
  simp only [mem_preimage, mem_Iic, mem_ofPred_eq]
  rw [hpeak _ (hWc ω)]
  exact ciSup_le_iff_of_continuous (hWc ω) d η

/-! ### Time reversal -/

-- The covariance of the reversed motion at `s ≤ u`, written with real numbers.
private theorem cov_reverse_eq {t s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (ht : 0 ≤ t)
    (hsu : s ≤ u) :
    min (max (t - s) 0) (max (t - u) 0) - min (max (t - s) 0) (max u t) -
      (min (max s t) (max (t - u) 0) - min (max s t) (max u t)) = s := by
  rcases le_total u t with h1 | h1
  · have h2 : s ≤ t := hsu.trans h1
    rw [max_eq_left (by linarith : 0 ≤ t - s), max_eq_left (by linarith : 0 ≤ t - u),
      max_eq_right h1, max_eq_right h2, min_eq_right (by linarith : t - u ≤ t - s),
      min_eq_left (by linarith : t - s ≤ t), min_eq_right (by linarith : t - u ≤ t), min_self]
    ring
  · rcases le_total s t with h2 | h2
    · rw [max_eq_left (by linarith : 0 ≤ t - s), max_eq_right (by linarith : t - u ≤ 0),
        max_eq_left h1, max_eq_right h2, min_eq_right (by linarith : (0 : ℝ) ≤ t - s),
        min_eq_left (by linarith : t - s ≤ u), min_eq_right ht, min_eq_left h1]
      ring
    · rw [max_eq_right (by linarith : t - s ≤ 0), max_eq_right (by linarith : t - u ≤ 0),
        max_eq_left h1, max_eq_left h2, min_self, min_eq_left hu, min_eq_right hs,
        min_eq_left hsu]
      ring

-- Seen backwards from time `t`, a Brownian motion is a Brownian motion: `u ↦ W (t - u) - W t`
-- on `[0, t]`, continued by `u ↦ W 0 - W u` (truncated subtraction).
private theorem isBrownianReal_reverse (hB : IsBrownianReal W P) (t : ℝ≥0) :
    IsBrownianReal (fun u ω ↦ W (t - u) ω - W (max u t) ω) P where
  toIsPreBrownianReal := by
    refine IsGaussianProcess.isPreBrownianReal_of_covariance ?_ (fun u ↦ ?_) (fun s u hsu ↦ ?_)
    · apply hB.isGaussianProcess.of_isGaussianProcess
      intro u
      exact ⟨{t - u, max u t},
        { toFun x := x ⟨t - u, by simp⟩ - x ⟨max u t, by simp⟩
          map_add' x y := by simp; abel
          map_smul' c x := by simp; ring }, by simp⟩
    · rw [integral_sub (hB.integrable_eval _) (hB.integrable_eval _), hB.integral_eval,
        hB.integral_eval, sub_zero]
    · have := hB.isGaussianProcess.isProbabilityMeasure
      rw [covariance_fun_sub_left, covariance_fun_sub_right, covariance_fun_sub_right,
        hB.covariance_eval, hB.covariance_eval, hB.covariance_eval, hB.covariance_eval]
      · have hs := s.2
        have hu := u.2
        have ht := t.2
        have hsu' : (s : ℝ) ≤ u := hsu
        simp only [NNReal.coe_min, NNReal.coe_max, NNReal.coe_sub_def]
        exact cov_reverse_eq hs hu ht hsu'
      all_goals first
        | exact (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
        | exact hB.isGaussianProcess.hasGaussianLaw_sub.memLp_two
  cont := by
    filter_upwards [hB.cont] with ω h
    exact (h.comp (continuous_const.sub continuous_id)).sub
      (h.comp (continuous_id.max continuous_const))

/-! ### Near-maximal times -/

-- A time `t ∈ (0, 1)` where the path is within `η` of its maximum on `[0, 1]` lies in a
-- measurable event of probability at most `(2/π) η² / √(t (1 - t))`: the maximum of
-- `W (t - u) - W t` over `u ≤ t` and that of `W (t + u) - W t` over `u ≤ 1 - t` are at most `η`,
-- and the two are independent.
private theorem exists_near_max_superset (hB : IsBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω, Continuous (W · ω)) {t : ℝ≥0} (ht0 : 0 < t) (ht1 : t < 1) {η : ℝ} (hη : 0 ≤ η) :
    ∃ E : Set Ω, MeasurableSet E ∧
      {ω | (⨆ s : Icc (0 : ℝ≥0) 1, W s ω) - η ≤ W t ω} ⊆ E ∧
      P E ≤ ENNReal.ofReal (2 / π * η ^ 2 / √(t * (1 - t))) := by
  set c : ℝ≥0 := 1 - t with hc
  have hc0 : 0 < c := tsub_pos_of_lt ht1
  -- the future increments and the past
  set Y : ℝ≥0 → Ω → ℝ := fun s ω ↦ W (t + s) ω - W t ω with hY
  set R : ℝ≥0 → Ω → ℝ := fun u ω ↦ W (t - u) ω - W (max u t) ω with hR
  have hYB : IsBrownianReal Y P := hB.shift t
  have hYm : ∀ s, Measurable (Y s) := fun s ↦ (hWm _).sub (hWm _)
  have hYc : ∀ ω, Continuous (Y · ω) := fun ω ↦
    ((hWc ω).comp (continuous_const.add continuous_id)).sub continuous_const
  have hRB : IsBrownianReal R P := isBrownianReal_reverse hB t
  have hRm : ∀ u, Measurable (R u) := fun u ↦ (hWm _).sub (hWm _)
  have hRc : ∀ ω, Continuous (R · ω) := fun ω ↦
    ((hWc ω).comp (continuous_const.sub continuous_id)).sub
      ((hWc ω).comp (continuous_id.max continuous_const))
  -- measurable functionals of the future and of the past
  obtain ⟨F₁, hF₁, hpeak₁⟩ := peak_factor c
  obtain ⟨F₂, hF₂, hpeak₂⟩ := peak_factor t
  let ext : (Iic t → ℝ) → ℝ≥0 → ℝ := fun z s ↦ z ⟨min s t, min_le_right _ _⟩
  have hext : Measurable ext := Measurable.of_eval fun s ↦ measurable_pi_apply _
  let G : (Iic t → ℝ) → ℝ := fun z ↦ F₂ (ext z) - z ⟨t, le_rfl⟩
  have hG : Measurable G := (hF₂.comp hext).sub (measurable_pi_apply _)
  let fut : Ω → ℝ≥0 → ℝ := fun ω s ↦ W (t + s) ω - W t ω
  let past : Ω → Iic t → ℝ := fun ω u ↦ W u ω
  have hind := (hB.toIsPreBrownianReal.indepFun_shift t).comp hF₁ hG
  set E₁ := (F₁ ∘ fut) ⁻¹' Iic η with hE₁
  set E₂ := (G ∘ past) ⁻¹' Iic η with hE₂
  have hfm : Measurable fut := Measurable.of_eval fun s ↦ (hWm _).sub (hWm _)
  have hpm : Measurable past := Measurable.of_eval fun u ↦ hWm _
  have hE₁m : MeasurableSet E₁ := (hF₁.comp hfm) measurableSet_Iic
  have hE₂m : MeasurableSet E₂ := (hG.comp hpm) measurableSet_Iic
  -- the two events in terms of the paths
  have hE₁' : E₁ = {ω | ∀ r ≤ c, Y r ω ≤ η} := by
    ext ω
    simp only [hE₁, mem_preimage, Function.comp_apply, mem_Iic, mem_ofPred_eq]
    rw [show F₁ (fut ω) = ⨆ r : Icc (0 : ℝ≥0) c, Y r ω from hpeak₁ _ (hYc ω)]
    exact ciSup_le_iff_of_continuous (hYc ω) c η
  have hE₂' : E₂ = {ω | ∀ u ≤ t, R u ω ≤ η} := by
    ext ω
    simp only [hE₂, mem_preimage, Function.comp_apply, mem_Iic, mem_ofPred_eq]
    have hcont : Continuous (ext (past ω)) := (hWc ω).comp (continuous_id.min continuous_const)
    change F₂ (ext (past ω)) - W t ω ≤ η ↔ _
    rw [hpeak₂ _ hcont, sub_le_iff_le_add, ciSup_le_iff_of_continuous hcont t]
    constructor
    · intro h u hu
      have := h (t - u) tsub_le_self
      simp only [ext, past, min_eq_left (tsub_le_self : t - u ≤ t)] at this
      simp only [hR, max_eq_right hu]
      linarith
    · intro h r hr
      have := h (t - r) tsub_le_self
      simp only [hR, max_eq_right (tsub_le_self : t - r ≤ t), tsub_tsub_cancel_of_le hr] at this
      simp only [ext, past, min_eq_left hr]
      linarith
  refine ⟨E₁ ∩ E₂, hE₁m.inter hE₂m, fun ω hω ↦ ?_, ?_⟩
  · -- a near-maximal time lies in both events
    simp only [mem_ofPred_eq] at hω
    have hb := (isCompact_Icc.bddAbove_image (hWc ω).continuousOn :
      BddAbove ((W · ω) '' Icc 0 1))
    have hf : BddAbove (range fun r : Icc (0 : ℝ≥0) 1 ↦ W r ω) :=
      hb.mono (by rintro _ ⟨r, rfl⟩; exact ⟨_, r.2, rfl⟩)
    have hle : ∀ s ≤ (1 : ℝ≥0), W s ω ≤ ⨆ s : Icc (0 : ℝ≥0) 1, W s ω := fun s hs ↦
      le_ciSup hf ⟨s, zero_le, hs⟩
    rw [hE₁', hE₂']
    refine ⟨fun r hr ↦ ?_, fun u hu ↦ ?_⟩
    · have : t + r ≤ 1 := by
        have := add_le_add_right hr t
        rwa [hc, add_tsub_cancel_of_le ht1.le] at this
      have := hle (t + r) this
      simp only [hY]
      linarith
    · have := hle (t - u) (tsub_le_self.trans ht1.le)
      simp only [hR, max_eq_right hu]
      linarith
  · -- independence and the two Gaussian masses
    have hmul : P (E₁ ∩ E₂) = P E₁ * P E₂ :=
      hind.measure_inter_preimage_eq_mul _ _ measurableSet_Iic measurableSet_Iic
    have h1 : P E₁ ≤ ENNReal.ofReal (2 * η / √(2 * π * c)) := by
      rw [hE₁', measure_forall_le_eq hYB hYm hYc hc0 η]
      exact gaussianReal_abs_le_le hc0.ne' η
    have h2 : P E₂ ≤ ENNReal.ofReal (2 * η / √(2 * π * t)) := by
      rw [hE₂', measure_forall_le_eq hRB hRm hRc ht0 η]
      exact gaussianReal_abs_le_le ht0.ne' η
    rw [hmul]
    calc P E₁ * P E₂ ≤ ENNReal.ofReal (2 * η / √(2 * π * c)) *
          ENNReal.ofReal (2 * η / √(2 * π * t)) := mul_le_mul' h1 h2
      _ = ENNReal.ofReal (2 / π * η ^ 2 / √(t * (1 - t))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hcr : (c : ℝ) = 1 - t := by
            rw [hc, NNReal.coe_sub ht1.le, NNReal.coe_one]
          have ht' : (0 : ℝ) < t := ht0
          have hc' : (0 : ℝ) < c := hc0
          rw [← hcr]
          have e1 : √(2 * π * c) * √(2 * π * t) = 2 * π * √(t * c) := by
            rw [← Real.sqrt_mul (by positivity), show 2 * π * c * (2 * π * t) =
              (2 * π) ^ 2 * (t * c) by ring, Real.sqrt_mul (by positivity),
              Real.sqrt_sq (by positivity)]
          have hpos : 0 < √(t * (c : ℝ)) := Real.sqrt_pos.2 (by positivity)
          field_simp
          rw [mul_assoc (η ^ 2), e1, mul_comm (t : ℝ) (c : ℝ)]
          ring

/-! ### The sum over a grid -/

-- `Σ_{j=1}^m 1/√j ≤ 2√m`.
private theorem sum_inv_sqrt_le (m : ℕ) : ∑ j ∈ Finset.Icc 1 m, 1 / √(j : ℝ) ≤ 2 * √(m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    set a := √(m : ℝ) with ha
    set b := √((m + 1 : ℕ) : ℝ) with hb
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have haa : a ^ 2 = m := Real.sq_sqrt (Nat.cast_nonneg _)
    have hbb : b ^ 2 = m + 1 := by rw [hb, Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring
    have hb0 : 0 < b := Real.sqrt_pos.2 (by positivity)
    have hab : a ≤ b := Real.sqrt_le_sqrt (by push_cast; linarith)
    have key : 1 / b ≤ 2 * (b - a) := by
      rw [div_le_iff₀ hb0]
      nlinarith [sq_nonneg (a - b)]
    linarith

-- `1 / √(t (1 - t)) ≤ √(2n) (1/√k + 1/√(n - k))` for `t = k/n` with `0 < k < n`.
private theorem inv_sqrt_le {k n : ℝ} (hk : 0 < k) (hkn : k < n) :
    1 / √(k / n * (1 - k / n)) ≤ √(2 * n) / √k + √(2 * n) / √(n - k) := by
  have hn : 0 < n := hk.trans hkn
  have hnk : 0 < n - k := by linarith
  have e : k / n * (1 - k / n) = k * (n - k) / n ^ 2 := by field_simp
  have h1 : ∀ a b : ℝ, 0 < a → 0 < b → a + b = n → a ≤ b →
      1 / √(a * b / n ^ 2) ≤ √(2 * n) / √a := by
    intro a b ha hb hab h
    have hle : a / (2 * n) ≤ a * b / n ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : n ≤ 2 * b := by linarith
      have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ a * n)
      nlinarith [this]
    calc 1 / √(a * b / n ^ 2) ≤ 1 / √(a / (2 * n)) :=
          one_div_le_one_div_of_le (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt hle)
      _ = √(2 * n) / √a := by
          rw [Real.sqrt_div ha.le, one_div_div]
  rcases le_total k (n - k) with h | h
  · rw [e]
    have := h1 k (n - k) hk hnk (by ring) h
    have : 0 ≤ √(2 * n) / √(n - k) := by positivity
    linarith
  · rw [e, mul_comm k]
    have := h1 (n - k) k hnk hk (by ring) h
    have : 0 ≤ √(2 * n) / √k := by positivity
    linarith

-- `Σ_{0 < k < n} 1 / √(t_k (1 - t_k)) ≤ 4√2 n` for `t_k = k/n`.
private theorem sum_inv_sqrt_grid_le (n : ℕ) :
    ∑ k ∈ Finset.Ioo 0 n, 1 / √((k : ℝ) / n * (1 - (k : ℝ) / n)) ≤ 4 * √2 * n := by
  have hsum : ∀ g : ℕ → ℝ, (∀ j, 0 ≤ g j) →
      ∑ k ∈ Finset.Ioo 0 n, g k ≤ ∑ j ∈ Finset.Icc 1 n, g j := fun g hg ↦
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk ↦ by simp only [Finset.mem_Ioo, Finset.mem_Icc] at hk ⊢; omega)
      (fun j _ _ ↦ hg j)
  have hrefl : ∑ k ∈ Finset.Ioo 0 n, 1 / √((n : ℝ) - k) =
      ∑ j ∈ Finset.Ioo 0 n, 1 / √(j : ℝ) := by
    refine Finset.sum_nbij' (fun k ↦ n - k) (fun j ↦ n - j) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Ioo] at hk ⊢
      omega
    · intro j hj
      simp only [Finset.mem_Ioo] at hj ⊢
      omega
    · intro k hk
      simp only [Finset.mem_Ioo] at hk
      omega
    · intro j hj
      simp only [Finset.mem_Ioo] at hj
      omega
    · intro k hk
      simp only [Finset.mem_Ioo] at hk
      rw [Nat.cast_sub hk.2.le]
  calc ∑ k ∈ Finset.Ioo 0 n, 1 / √((k : ℝ) / n * (1 - (k : ℝ) / n))
      ≤ ∑ k ∈ Finset.Ioo 0 n, (√(2 * n) / √(k : ℝ) + √(2 * n) / √((n : ℝ) - k)) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        simp only [Finset.mem_Ioo] at hk
        exact inv_sqrt_le (by exact_mod_cast hk.1) (by exact_mod_cast hk.2)
    _ = √(2 * n) * (∑ k ∈ Finset.Ioo 0 n, 1 / √(k : ℝ) +
          ∑ k ∈ Finset.Ioo 0 n, 1 / √((n : ℝ) - k)) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
    _ ≤ √(2 * n) * (2 * √(n : ℝ) + 2 * √(n : ℝ)) := by
        rw [hrefl]
        have h := (hsum (fun j ↦ 1 / √(j : ℝ)) fun j ↦ by positivity).trans (sum_inv_sqrt_le n)
        gcongr
    _ = 4 * √2 * n := by
        rw [Real.sqrt_mul (by norm_num), show √2 * √(n : ℝ) * (2 * √(n : ℝ) + 2 * √(n : ℝ)) =
          4 * √2 * √(n : ℝ) ^ 2 by ring, Real.sq_sqrt (Nat.cast_nonneg _)]

/-! ### The theorem -/

/-- **Bounds on the rises and on the times near the maximum of a Brownian motion with continuous
paths, for $\eta \ge 0$.** Let $W$ be a Brownian motion whose values $W_t$ are measurable and whose
paths are continuous, let $M = \max_{0 \le s \le 1} W_s$ be the maximum of the path on $[0, 1]$, and
let $\eta \ge 0$.

1. For $a \ge 0$ and $\delta > 0$, the probability that $W_s > W_a + \eta$ for some
   $s \in [a, a + \delta]$ is at most $e^{-\eta^2/(2\delta)}$.
2. For $0 < t < 1$, $P(W_t \ge M - \eta) \le \frac{2}{\pi} \frac{\eta^2}{\sqrt{t(1 - t)}}$.
3. For $n \ge 1$, the mean number of integers $0 \le k \le n$ with $W_{k/n} \ge M - \eta$ is at
   most $2 + \frac{8\sqrt2}{\pi} n \eta^2$.

The first bound holds because the maximum of the increments on $[a, a + \delta]$ has the law of the
absolute value of a Gaussian variable of variance $\delta$. For the second, $W_t \ge M - \eta$
forces $\max_{0 \le u \le t} (W_{t - u} - W_t) \le \eta$ and $\max_{0 \le u \le 1 - t} (W_{t + u} -
W_t) \le \eta$; the two maxima are independent, and each has the law of the absolute value of a
Gaussian variable, of variance $t$ and $1 - t$. The third follows by summing the second over $0 < k
< n$; the two ends count for at most $2$. So near-maximal points are rare: with $\eta$ of order
$n^{-1/2}$, the size of the oscillations of the path on an interval of length $1/n$, their mean
number stays bounded.

Source: [J.-B. Grill, M. Valko and R. Munos, *Optimistic Optimization of a Brownian*, NeurIPS 2018
(read: Sections 1 to 3 and their proofs)][grill2018optimistic], who bound the mean number of
near-maximal points of the grid of step $2^{-h}$ by $6 \eta^2 2^h$, through the Brownian meander,
and deduce that the near-optimality dimension of Brownian motion is $0$ in expectation; for small
$\eta$ a constant term has to be added to their bound, which does not affect their theorem. Derived
here: the three bounds as stated, the second from the independence of the past and the future of
$t$, with their proofs. -/
theorem measure_rise_and_near_max_le (hB : IsBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω, Continuous (W · ω)) {η : ℝ} (hη : 0 ≤ η) :
    (∀ a δ : ℝ≥0, 0 < δ → P {ω | ∃ s ∈ Icc a (a + δ), W a ω + η < W s ω} ≤
      ENNReal.ofReal (Real.exp (-η ^ 2 / (2 * δ)))) ∧
    (∀ t : ℝ≥0, 0 < t → t < 1 →
      P {ω | (⨆ s : Icc (0 : ℝ≥0) 1, W s ω) - η ≤ W t ω} ≤
        ENNReal.ofReal (2 / π * η ^ 2 / √(t * (1 - t)))) ∧
    ∀ n : ℕ, 0 < n →
      ∫⁻ ω, (#{k ∈ Finset.range (n + 1) |
          (⨆ s : Icc (0 : ℝ≥0) 1, W s ω) - η ≤ W (((k : ℕ) : ℝ≥0) / n) ω} : ℝ≥0∞) ∂P ≤
        ENNReal.ofReal (2 + 8 * √2 / π * n * η ^ 2) := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨fun a δ hδ ↦ ?_, fun t ht0 ht1 ↦ ?_, fun n hn ↦ ?_⟩
  · set Y : ℝ≥0 → Ω → ℝ := fun s ω ↦ W (a + s) ω - W a ω with hY
    have hYB : IsBrownianReal Y P := hB.shift a
    have hYm : ∀ s, Measurable (Y s) := fun s ↦ (hWm _).sub (hWm _)
    have hYc : ∀ ω, Continuous (Y · ω) := fun ω ↦
      ((hWc ω).comp (continuous_const.add continuous_id)).sub continuous_const
    have hA := measurableSet_forall_le hYm hYc δ η
    have hset : {ω | ∃ s ∈ Icc a (a + δ), W a ω + η < W s ω} = {ω | ∀ r ≤ δ, Y r ω ≤ η}ᶜ := by
      ext ω
      simp only [mem_ofPred_eq, mem_compl_iff, not_forall, not_le, exists_prop]
      constructor
      · rintro ⟨s, hs, h⟩
        refine ⟨s - a, tsub_le_iff_left.2 hs.2, ?_⟩
        simp only [hY, add_tsub_cancel_of_le hs.1]
        linarith
      · rintro ⟨r, hr, h⟩
        refine ⟨a + r, ⟨le_self_add, add_le_add_right hr a⟩, ?_⟩
        simp only [hY] at h
        linarith
    rw [hset, prob_compl_eq_one_sub hA, measure_forall_le_eq hYB hYm hYc hδ η,
      ← prob_compl_eq_one_sub (measurableSet_le continuous_abs.measurable measurable_const)]
    have he : {x : ℝ | |x| ≤ η}ᶜ = {x | η < |x|} := by
      ext x
      simp
    rw [he]
    exact gaussianReal_lt_abs_le hδ.ne' hη
  · obtain ⟨E, -, hsub, hP⟩ := exists_near_max_superset hB hWm hWc ht0 ht1 hη
    exact (measure_mono hsub).trans hP
  set M : Ω → ℝ := fun ω ↦ ⨆ s : Icc (0 : ℝ≥0) 1, W s ω with hM
  set b : ℕ → ℝ := fun k ↦ 2 / π * η ^ 2 / √((k : ℝ) / n * (1 - (k : ℝ) / n)) with hb
  have hsup : ∀ k ∈ Finset.Ioo 0 n, ∃ E : Set Ω, MeasurableSet E ∧
      {ω | M ω - η ≤ W (((k : ℕ) : ℝ≥0) / n) ω} ⊆ E ∧ P E ≤ ENNReal.ofReal (b k) := by
    intro k hk
    simp only [Finset.mem_Ioo] at hk
    have hn' : (0 : ℝ≥0) < n := by exact_mod_cast hn
    have ht0 : (0 : ℝ≥0) < (k : ℝ≥0) / n := div_pos (by exact_mod_cast hk.1) hn'
    have ht1 : (k : ℝ≥0) / n < 1 := (div_lt_one hn').2 (by exact_mod_cast hk.2)
    obtain ⟨E, hEm, hsub, hP⟩ := exists_near_max_superset hB hWm hWc ht0 ht1 hη
    refine ⟨E, hEm, hsub, hP.trans_eq ?_⟩
    simp only [hb, NNReal.coe_div, NNReal.coe_natCast]
  choose! E hEm hEsub hEP using hsup
  -- the count is at most `2` plus the number of interior points in the events
  have hpt : ∀ ω, (#{k ∈ Finset.range (n + 1) | M ω - η ≤ W (((k : ℕ) : ℝ≥0) / n) ω} : ℝ≥0∞) ≤
      2 + ∑ k ∈ Finset.Ioo 0 n, (E k).indicator 1 ω := by
    intro ω
    have hsplit : {k ∈ Finset.range (n + 1) | M ω - η ≤ W (((k : ℕ) : ℝ≥0) / n) ω} ⊆
        {0, n} ∪ {k ∈ Finset.Ioo 0 n | M ω - η ≤ W (((k : ℕ) : ℝ≥0) / n) ω} := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_Ioo]
      rcases Nat.eq_zero_or_pos k with h | h
      · exact Or.inl (Or.inl h)
      · by_cases hkn : k = n
        · exact Or.inl (Or.inr hkn)
        · exact Or.inr ⟨⟨h, by omega⟩, hk.2⟩
    have hcard := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
    have h2 : ({0, n} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    have hint : (#{k ∈ Finset.Ioo 0 n | M ω - η ≤ W (((k : ℕ) : ℝ≥0) / n) ω} : ℝ≥0∞) ≤
        ∑ k ∈ Finset.Ioo 0 n, (E k).indicator 1 ω := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      split_ifs with h
      · have : ω ∈ E k := hEsub k hk h
        simp [Set.indicator_of_mem this]
      · simp
    calc (#{k ∈ Finset.range (n + 1) | M ω - η ≤ W (((k : ℕ) : ℝ≥0) / n) ω} : ℝ≥0∞)
        ≤ (2 + #{k ∈ Finset.Ioo 0 n | M ω - η ≤ W (((k : ℕ) : ℝ≥0) / n) ω} : ℕ) := by
          exact_mod_cast hcard.trans (Nat.add_le_add_right h2 _)
      _ ≤ 2 + ∑ k ∈ Finset.Ioo 0 n, (E k).indicator 1 ω := by
          push_cast
          gcongr
  have hbsum : ∑ k ∈ Finset.Ioo 0 n, b k ≤ 8 * √2 / π * n * η ^ 2 := by
    have h := sum_inv_sqrt_grid_le n
    calc ∑ k ∈ Finset.Ioo 0 n, b k =
        2 / π * η ^ 2 * ∑ k ∈ Finset.Ioo 0 n, 1 / √((k : ℝ) / n * (1 - (k : ℝ) / n)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [hb]
          ring
      _ ≤ 2 / π * η ^ 2 * (4 * √2 * n) := by gcongr
      _ = 8 * √2 / π * n * η ^ 2 := by ring
  have hb0 : ∀ k, 0 ≤ b k := fun k ↦ by simp only [hb]; positivity
  calc ∫⁻ ω, (#{k ∈ Finset.range (n + 1) | M ω - η ≤ W (((k : ℕ) : ℝ≥0) / n) ω} : ℝ≥0∞) ∂P
      ≤ ∫⁻ ω, (2 + ∑ k ∈ Finset.Ioo 0 n, (E k).indicator 1 ω) ∂P := lintegral_mono hpt
    _ = 2 + ∑ k ∈ Finset.Ioo 0 n, P (E k) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_finsetSum _ fun k hk ↦ measurable_one.indicator (hEm k hk)]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [lintegral_indicator_one (hEm k hk)]
    _ ≤ 2 + ∑ k ∈ Finset.Ioo 0 n, ENNReal.ofReal (b k) := by
        gcongr with k hk
        exact hEP k hk
    _ = ENNReal.ofReal (2 + ∑ k ∈ Finset.Ioo 0 n, b k) := by
        rw [ENNReal.ofReal_add (by norm_num) (Finset.sum_nonneg fun k _ ↦ hb0 k),
          ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hb0 k]
        simp
    _ ≤ ENNReal.ofReal (2 + 8 * √2 / π * n * η ^ 2) := by
        gcongr

end Cslib.MachineLearning.OptimisticOptimization
