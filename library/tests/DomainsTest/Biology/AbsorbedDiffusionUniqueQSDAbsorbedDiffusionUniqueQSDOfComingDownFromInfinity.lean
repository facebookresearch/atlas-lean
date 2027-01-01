/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.AbsorbedDiffusionUniqueQSDAbsorbedDiffusionUniqueQSDOfComingDownFromInfinity
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Tests for the uniqueness of the quasi-stationary distribution

The logistic Feller diffusion `dZ = Z (1 - Z) dt + √Z dW` on the half line, absorbed at zero, with
the Lyapunov function `V(z) = 1 + z²`. The four hypotheses are checked for it, and the theorem is
applied to any measurable family of its absorbed laws.
-/

namespace DomainsTest.Biology.AbsorbedDiffusionUniqueQSD

open MeasureTheory Filter Set Topology
open WantedExt.Biology.AbsorbedDiffusionQuasiStationaryWanted
open WantedExt.Biology.AbsorbedDiffusionUniqueQSDWanted
open scoped ENNReal NNReal BoundedContinuousFunction

/-- The diffusion coefficient `a(s) = s` of the logistic Feller diffusion. -/
private def a : Fin 1 → ℝ → ℝ := fun _ s => s

/-- The logistic drift `b(z) = z (1 - z)`. -/
private def b : (Fin 1 → ℝ) → Fin 1 → ℝ := fun z i => z i * (1 - z i)

/-- The Lyapunov function `V(z) = 1 + z²`. -/
private def V : (Fin 1 → ℝ) → ℝ := fun z => 1 + z 0 ^ 2

private theorem line_derivative {f : (Fin 1 → ℝ) → ℝ} {g : ℝ → ℝ} {g' : ℝ}
    {z : Fin 1 → ℝ} (hz : 0 ≤ z 0) (hf : ∀ y : Fin 1 → ℝ, 0 ≤ y 0 → f y = g (y 0))
    (hg : HasDerivAt g g' (z 0)) (i : Fin 1) : coordinateDerivative 1 f i z = g' := by
  have hset : (fun t : ℝ => z + t • (Pi.single i 1 : Fin 1 → ℝ)) ⁻¹' closedOrthant 1 =
      Ici (-z 0) := by
    ext t
    simp [closedOrthant, Subsingleton.elim i 0, neg_le_iff_add_nonneg']
  rw [coordinateDerivative, lineDerivWithin, hset]
  have h1 : HasDerivWithinAt (fun t : ℝ => g (z 0 + t)) g' (Ici (-z 0)) 0 := by
    have : HasDerivAt g g' (z 0 + 0) := by simpa using hg
    simpa using (this.comp_const_add (z 0) 0).hasDerivWithinAt
  refine (h1.congr_of_mem (fun t ht => ?_) (by simpa using hz)).derivWithin
    ((uniqueDiffOn_Ici _) _ (by simpa using hz))
  have ht' : 0 ≤ z 0 + t := by have := mem_Ici.1 ht; linarith
  rw [hf _ (by simpa [Subsingleton.elim i 0] using ht')]
  simp [Subsingleton.elim i 0]

private theorem norm_eq (z : Fin 1 → ℝ) (hz : 0 ≤ z 0) : ‖z‖ = z 0 := by
  rw [Pi.norm_def, Finset.univ_unique, Finset.sup_singleton]
  simp [abs_of_nonneg hz]

private theorem tendsto_line {s : Set (Fin 1 → ℝ)} (hs : ∀ z ∈ s, 0 ≤ z 0)
    {f : (Fin 1 → ℝ) → ℝ} {g : ℝ → ℝ} {l : Filter ℝ} (hg : Tendsto g atTop l)
    (hf : ∀ z ∈ s, f z = g (z 0)) : Tendsto f (spatialInfinity 1 s) l := by
  have h1 : Tendsto (fun z : Fin 1 → ℝ => g ‖z‖) (spatialInfinity 1 s) l :=
    hg.comp (tendsto_comap.mono_left inf_le_left)
  refine h1.congr' ?_
  filter_upwards [mem_inf_of_right (mem_principal_self s)] with z hz
  rw [norm_eq z (hs z hz), hf z hz]

private theorem dV (z : Fin 1 → ℝ) (hz : 0 ≤ z 0) (i : Fin 1) :
    coordinateDerivative 1 V i z = 2 * z 0 :=
  line_derivative (g := fun s => 1 + s ^ 2) hz (fun _ _ => rfl)
    (by simpa using (hasDerivAt_pow 2 (z 0)).const_add 1) i

private theorem ddV (z : Fin 1 → ℝ) (hz : 0 ≤ z 0) (i : Fin 1) :
    coordinateDerivative 1 (coordinateDerivative 1 V i) i z = 2 :=
  line_derivative (g := fun s => 2 * s) hz (fun y hy => dV y hy i)
    (by simpa using (hasDerivAt_id (z 0)).const_mul 2) i

private theorem db (z : Fin 1 → ℝ) (hz : 0 ≤ z 0) (i : Fin 1) :
    coordinateDerivative 1 (fun y => b y i) i z = 1 - 2 * z 0 := by
  refine line_derivative (g := fun s => s * (1 - s)) hz
    (fun y _ => by simp [b, Subsingleton.elim i 0]) ?_ i
  have := (hasDerivAt_id' (z 0)).mul ((hasDerivAt_id' (z 0)).const_sub 1)
  exact this.congr_deriv (by ring)

private theorem drift_V (z : Fin 1 → ℝ) (hz : 0 ≤ z 0) :
    driftDerivative 1 b V z = 2 * z 0 ^ 2 * (1 - z 0) := by
  simp [driftDerivative, dV z hz, b]; ring

private theorem da (i : Fin 1) (s : ℝ) (hs : 0 ≤ s) : derivWithin (a i) (Ici 0) s = 1 :=
  (hasDerivAt_id s).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 s hs)

private theorem h1 : DiffusionHypotheses 1 a := by
  refine fun i => ⟨contDiffOn_id, rfl, by rw [da i 0 le_rfl]; exact one_pos, fun s hs => hs,
    ⟨1, ?_⟩, ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with s hs
    have h0 : (0 : ℝ) ≤ s := by linarith
    have : derivWithin (derivWithin (a i) (Ici 0)) (Ici 0) s = 0 := by
      rw [derivWithin_congr (f := fun _ => (1 : ℝ)) (fun y hy => da i y hy) (da i s h0)]
      simp
    rw [this, da i s h0]
    simpa [a] using inv_le_one_of_one_le₀ hs
  · by_contra hne
    have hint : IntegrableOn (fun s : ℝ => s ^ (-(1 / 2) : ℝ)) (Ioi 1) := by
      refine ⟨(measurable_id.pow_const _).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal]
      · refine lt_of_le_of_lt (lintegral_mono_set Ioi_subset_Ici_self) ?_
        refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ici fun s hs => ?_)
          (lt_top_iff_ne_top.2 hne)
        have : (0 : ℝ) ≤ s := zero_le_one.trans hs
        simp only [a]
        rw [Real.rpow_neg this, Real.sqrt_eq_rpow]
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        exact Real.rpow_nonneg (zero_le_one.trans (le_of_lt hs)) _
    exact absurd ((integrableOn_Ioi_rpow_iff one_pos).1 hint) (by norm_num)

private theorem h2 : DriftHypotheses 1 b := by
  refine ⟨fun i => ContDiff.contDiffOn ?_, fun z _ i hi => by simp [b, hi]⟩
  simp only [b]
  fun_prop

private theorem cubic_atBot : Tendsto (fun s : ℝ => 2 * s ^ 2 * (1 - s)) atTop atBot := by
  refine Tendsto.atTop_mul_atBot₀ ?_ (tendsto_const_nhds.add_atBot tendsto_neg_atTop_atBot)
  exact (tendsto_pow_atTop two_ne_zero).const_mul_atTop two_pos

private theorem h3 : LyapunovHypotheses 1 a b V := by
  refine ⟨ContDiff.contDiffOn (by unfold V; fun_prop),
    fun z _ => by simp only [V]; positivity,
    tendsto_line (s := closedOrthant 1) (g := fun s => 1 + s ^ 2) (fun z hz => hz 0)
      (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)) fun _ _ => rfl,
    tendsto_line (s := closedOrthant 1) (fun z hz => hz 0) cubic_atBot fun z hz => drift_V z (hz 0),
    ⟨fun s => s, continuousOn_id, fun _ h => h, fun β hβ i => ?_, fun z _ => ?_⟩, ?_,
    ⟨5, 2, by norm_num, by norm_num, fun z hz hR => ?_⟩⟩
  · have h0 : IntegrableOn (fun s : ℝ => Real.exp (-β * s)) (Ici 1) :=
      (integrableOn_Ici_iff_integrableOn_Ioi).2 (exp_neg_integrableOn_Ioi 1 hβ)
    refine Integrable.mono' h0 (by
      simp only [a]
      exact Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    have hs' : (1 : ℝ) ≤ s := hs
    rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (by simp only [a]; linarith))]
    exact div_le_self (Real.exp_pos _).le hs'
  · simp only [Finset.univ_unique, Finset.sum_singleton, V, Fin.default_eq_zero]
    nlinarith [sq_nonneg (z 0 - 1)]
  · refine squeeze_zero_norm' (a := fun z : Fin 1 → ℝ => 8 / ‖z‖) ?_
      ((tendsto_const_nhds.div_atTop tendsto_id).comp (tendsto_comap.mono_left inf_le_left))
    have hbig : ∀ᶠ z : Fin 1 → ℝ in spatialInfinity 1 (orthant 1), 2 ≤ ‖z‖ :=
      (tendsto_comap.mono_left inf_le_left).eventually (eventually_ge_atTop 2)
    filter_upwards [hbig, mem_inf_of_right (mem_principal_self (orthant 1))] with z hz ho
    have h0 : 0 < z 0 := ho 0
    rw [norm_eq z h0.le] at hz ⊢
    simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, db z h0.le,
      dV z h0.le, ddV z h0.le, da 0 _ h0.le, drift_V z h0.le]
    simp only [a, b]
    have e1 : |1 - 2 * z 0| = 2 * z 0 - 1 := by rw [abs_of_nonpos (by linarith)]; ring
    have e2 : |1 * (z 0 * (1 - z 0))| / z 0 = z 0 - 1 := by
      rw [one_mul, abs_mul, abs_of_pos h0, mul_div_cancel_left₀ _ h0.ne',
        abs_of_nonpos (by linarith)]
      ring
    have e3 : 0 < 2 * z 0 ^ 2 * (z 0 - 1) := mul_pos (by positivity) (by linarith)
    rw [e1, e2, one_mul, abs_of_pos (by linarith : 0 < 2 * z 0),
      abs_of_pos (by linarith : 0 < z 0 * 2), norm_div, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by linarith),
      show 2 * z 0 ^ 2 * (1 - z 0) = -(2 * z 0 ^ 2 * (z 0 - 1)) by ring, abs_neg, abs_of_pos e3,
      div_le_div_iff₀ e3 h0]
    nlinarith [mul_pos h0 h0, mul_nonneg (mul_pos h0 h0).le (sub_nonneg.2 hz)]
  · have h0 : 0 < z 0 := hz 0
    have h2 : 2 ≤ z 0 := by
      by_contra h
      exact hR fun i => by rw [Subsingleton.elim i 0]; exact not_le.1 h
    simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, dV z h0.le,
      drift_V z h0.le, a, b, sq_abs]
    have h7 : (z 0 * (1 - z 0)) ^ 2 / z 0 = z 0 * (1 - z 0) ^ 2 := by field_simp
    rw [h7]
    nlinarith [mul_pos h0 h0, mul_nonneg (mul_pos h0 h0).le (sub_nonneg.2 h2),
      mul_nonneg h0.le (sub_nonneg.2 h2)]

private theorem h4 : ComingDownFromInfinityHypotheses 1 a b V := by
  refine ⟨1 / 4, 1 / 2, 4, by norm_num, by norm_num, by norm_num, ?_, fun z hz hR => ?_⟩
  · have hz0 : ∀ z ∈ orthant 1, 0 ≤ z 0 := fun z hz => (hz 0).le
    refine squeeze_zero' (g := fun z : Fin 1 → ℝ => 4 / ‖z‖) ?_ ?_
      ((tendsto_const_nhds.div_atTop tendsto_id).comp (tendsto_comap.mono_left inf_le_left))
    · filter_upwards [mem_inf_of_right (mem_principal_self (orthant 1))] with z hz
      exact mul_nonneg (Real.rpow_nonneg (by simp only [V]; positivity) _)
        (Finset.sum_nonneg fun i _ => mul_nonneg (hz i).le (sq_nonneg _))
    · filter_upwards [mem_inf_of_right (mem_principal_self (orthant 1))] with z hz
      have h0 : 0 < z 0 := hz 0
      have hV : 1 ≤ V z := by simp only [V]; nlinarith [sq_nonneg (z 0)]
      have hV0 : 0 < V z := by linarith
      rw [norm_eq z h0.le]
      simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, dV z h0.le, a,
        sq_abs]
      have h5 : V z ^ (-(1 / 2) - 2 : ℝ) ≤ (V z ^ 2)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_neg hV0.le]
        exact Real.rpow_le_rpow_of_exponent_le hV (by norm_num)
      refine (mul_le_mul_of_nonneg_right h5 (by positivity)).trans ?_
      rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) h0]
      simp only [V]
      nlinarith [sq_nonneg (z 0), pow_pos h0 4]
  · have h0 : 0 < z 0 := hz 0
    have h2 : 4 ≤ z 0 := by
      by_contra h
      exact hR fun i => by rw [Subsingleton.elim i 0]; exact ⟨h0, not_le.1 h⟩
    simp only [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, ddV z h0.le,
      drift_V z h0.le, a]
    have h5 : V z ^ (1 / 2 + 1 : ℝ) ≤ (5 / 4 * z 0) ^ 3 := by
      have h6 : V z ≤ (5 / 4 * z 0) ^ 2 := by simp only [V]; nlinarith
      calc V z ^ (1 / 2 + 1 : ℝ) ≤ ((5 / 4 * z 0) ^ 2) ^ (1 / 2 + 1 : ℝ) :=
            Real.rpow_le_rpow (by simp only [V]; positivity) h6 (by norm_num)
        _ = (5 / 4 * z 0) ^ 3 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
            norm_num
    nlinarith [mul_pos h0 h0, mul_nonneg (mul_pos h0 h0).le (sub_nonneg.2 h2)]

/-- The hypotheses hold for the logistic Feller diffusion `dZ = Z (1 - Z) dt + √Z dW`, so any
measurable family of its absorbed laws has exactly one quasi-stationary distribution. -/
example (P : orthant 1 → Measure (Path 1)) (hP : Measurable P)
    (hmodel : ∀ x, IsAbsorbedDiffusionLaw 1 a b x (P x)) :
    ∃! μ : Measure (orthant 1), IsQSD 1 P μ := by
  obtain ⟨-, μ, -, -, hμ, huniq, -⟩ :=
    absorbedDiffusion_uniqueQSD_of_comingDownFromInfinity 1 one_pos a b V h1 h2 h3 h4 P hP hmodel
  exact ⟨μ, hμ, huniq⟩

/-- For each bounded continuous `f`, the survival expectations converge to a common scalar limit
from every starting point, and exit times from large values have a uniform exponential moment. -/
example (P : orthant 1 → Measure (Path 1)) (hP : Measurable P)
    (hmodel : ∀ x, IsAbsorbedDiffusionLaw 1 a b x (P x)) (f : orthant 1 →ᵇ ℝ) :
    (∃ L : ℝ, ∀ x : orthant 1, Tendsto
      (fun t : ℝ≥0 => survivalExpectation 1 P (Measure.dirac x) f t) atTop (𝓝 L)) ∧
    ∃ (R : ℝ) (M : ℝ≥0∞), M < ⊤ ∧ ∀ x : orthant 1, R ≤ x.val 0 →
      exponentialExitMoment 1 P 7 R x ≤ M := by
  obtain ⟨hexit, μ, r, ε₀, -, -, hr, hε, hεr, hconv, -⟩ :=
    absorbedDiffusion_uniqueQSD_of_comingDownFromInfinity 1 one_pos a b V h1 h2 h3 h4 P hP hmodel
  refine ⟨⟨∫ y, f y ∂μ, fun x => ?_⟩, ?_⟩
  · have h := (hconv (Measure.dirac x) inferInstance).2 f (ε₀ / 2) (by linarith) (by linarith)
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun t => ?_) h)
    rw [Real.dist_eq]
    exact le_mul_of_one_le_left (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg (by linarith) t.2))
  · obtain ⟨R, M, -, hM, h⟩ := hexit 7 (by norm_num)
    exact ⟨R, M, hM, fun x hx => h x fun hbox => absurd (hbox 0).2 (not_lt.2 hx)⟩

end DomainsTest.Biology.AbsorbedDiffusionUniqueQSD
