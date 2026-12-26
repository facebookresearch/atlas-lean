/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.BiomarkerSheddingSDE
public import Domains.Biology.CancerGenomics.DetectionDelay.PathTaylor
public import MathlibExt.Probability.ItoDensity
import MathlibExt.Probability.SDE.TimeIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic coordinates for a deterministic starting time

Use the explicit multiplicative path with Brownian increments based at `a`. The
elapsed clock is the nonnegative difference from `a`, so the path is constant before
that time. The zero-start moment identities apply on this clock. The stochastic
integral, in contrast, must still be identified in the original filtration.
-/

open MeasureTheory ProbabilityTheory Filter Real Set Topology
open scoped NNReal ENNReal
open Domains.Biology.CancerGenomics.BiomarkerSheddingSDE

namespace Domains.Biology.CancerGenomics.DetectionDelay

@[expose] public noncomputable section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
variable {W : ℝ≥0 → Ω → ℝ} {f : ℝ → ℝ} {σ η x : ℝ} {a t : ℝ≥0}

/-- Log-coordinate drift of the multiplicative equation. -/
def logDrift (f : ℝ → ℝ) (η σ s y : ℝ) : ℝ := f s * exp (-y) - η - σ ^ 2 / 2

/-- The explicit path in elapsed time: the zero-start formula with translated source,
Brownian increments from `a`, and elapsed clock `t - a` in nonnegative reals. -/
def started (W : ℝ≥0 → Ω → ℝ) (f : ℝ → ℝ) (η σ : ℝ) (a : ℝ≥0) (x : ℝ)
    (t : ℝ≥0) (ω : Ω) :=
  multPath σ η x (fun s => f (a + s)) (fun s ω => W (a + s) ω - W a ω) (t - a) ω

/-- The started path has value `x` at and before its starting time. -/
theorem started_before (ht : t ≤ a) (W : ℝ≥0 → Ω → ℝ) (f : ℝ → ℝ) (η σ x : ℝ) (ω : Ω) :
    started W f η σ a x t ω = x := by
  simp [started, tsub_eq_zero_of_le ht, multPath, propagator]

/-- By `multPath_pos` applied to the translated input, nonnegativity on `[0,∞)`
and a positive initial level give strict positivity at every time and outcome. -/
theorem started_pos (hf0 : ∀ s, 0 ≤ s → 0 ≤ f s) (hx : 0 < x)
    (W : ℝ≥0 → Ω → ℝ) (η σ : ℝ) (a t : ℝ≥0) (ω : Ω) : 0 < started W f η σ a x t ω :=
  multPath_pos hx (fun _ hs => hf0 _ (add_nonneg a.coe_nonneg hs)) _ _

private def factor (W : ℝ≥0 → Ω → ℝ) (η σ : ℝ) (a : ℝ≥0) (ω : Ω) (s : ℝ) :=
  exp (σ * (W (a + s.toNNReal) ω - W a ω) - (η + σ ^ 2 / 2) * s)

private def remaining (W : ℝ≥0 → Ω → ℝ) (f : ℝ → ℝ) (η σ : ℝ) (a : ℝ≥0) (x : ℝ)
    (ω : Ω) (s : ℝ) := x + ∫ u in (0 : ℝ)..s, f (a + u) / factor W η σ a ω u

private theorem started_factor (W : ℝ≥0 → Ω → ℝ) (f : ℝ → ℝ) (η σ : ℝ) (a : ℝ≥0)
    (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    started W f η σ a x t ω = factor W η σ a ω (t - a : ℝ≥0) *
      remaining W f η σ a x ω (t - a : ℝ≥0) := by
  let r := t - a
  let U := fun s ω => W (a + s) ω - W a ω
  have e₀ : propagator σ η U 0 r ω = factor W η σ a ω r := by
    simp [propagator, factor, U]
  have e (u : ℝ) (hu : u ∈ uIcc 0 (r : ℝ)) :
      propagator σ η U u.toNNReal r ω * f (a + u) =
        factor W η σ a ω r * (f (a + u) / factor W η σ a ω u) := by
    rw [uIcc_of_le r.coe_nonneg] at hu
    have he : propagator σ η U u.toNNReal r ω = factor W η σ a ω r / factor W η σ a ω u := by
      unfold propagator factor U
      rw [Real.toNNReal_coe, Real.coe_toNNReal u hu.1, ← Real.exp_sub]
      congr 1
      ring
    rw [he]
    ring
  unfold started multPath remaining
  rw [e₀, intervalIntegral.integral_congr e, intervalIntegral.integral_const_mul]
  ring

private theorem continuous_factor (hWc : ∀ ω, Continuous (W · ω)) (η σ : ℝ) (a : ℝ≥0) (ω : Ω) :
    Continuous (factor W η σ a ω) := by
  have hh : Continuous (fun s : ℝ => W (a + s.toNNReal) ω) :=
    (hWc ω).comp (continuous_const.add continuous_real_toNNReal)
  unfold factor
  fun_prop

private theorem continuous_density (hWc : ∀ ω, Continuous (W · ω)) (hf : Continuous f)
    (η σ : ℝ) (a : ℝ≥0) (ω : Ω) :
    Continuous (fun u : ℝ => f (a + u) / factor W η σ a ω u) := by
  exact (hf.comp (continuous_const.add continuous_id)).div (continuous_factor hWc η σ a ω)
    (fun _ => (exp_pos _).ne')

/-- With continuous input and continuous driving paths, every started path is continuous. -/
theorem started_continuous (hWc : ∀ ω, Continuous (W · ω)) (hf : Continuous f)
    (η σ : ℝ) (a : ℝ≥0) (x : ℝ) (ω : Ω) : Continuous (started W f η σ a x · ω) := by
  simp_rw [started_factor]
  have h := continuous_density hWc hf η σ a ω
  have hr : Continuous (remaining W f η σ a x ω) := continuous_const.add
    (intervalIntegral.continuous_primitive (fun _ _ => h.intervalIntegrable ..) 0)
  exact ((continuous_factor hWc η σ a ω).mul hr).comp
    (NNReal.continuous_coe.comp (continuous_id.sub continuous_const))

private theorem started_adapted (hWc : ∀ ω, Continuous (W · ω)) (hWF : Adapted F W)
    (hf : Continuous f) (η σ : ℝ) (a : ℝ≥0) (x : ℝ) : Adapted F (started W f η σ a x) := by
  intro t
  rcases le_total t a with ht|ht
  · have he : started W f η σ a x t = fun _ => x := funext (started_before ht W f η σ x)
    rw [he]
    exact measurable_const
  let r := t - a
  have hr : a + r = t := add_tsub_cancel_of_le ht
  have hW (p : ℝ≥0) (hp : p ≤ t) : Measurable[F t] (W p) := (hWF p).mono (F.mono hp) le_rfl
  have hE (s : ℝ) (hs : s.toNNReal ≤ r) : Measurable[F t] (fun ω => factor W η σ a ω s) := by
    have h := hW (a + s.toNNReal) ((add_le_add_right hs a).trans_eq hr)
    exact Real.continuous_exp.measurable.comp (((h.sub (hW a ht)).const_mul σ).sub_const _)
  let Q := fun (u : ℝ) (ω : Ω) => f (a + min u (r : ℝ)) / factor W η σ a ω (min u (r : ℝ))
  have hQ : ∀ u, Measurable[F t] (Q u) := by
    intro u
    have he : (min u (r : ℝ)).toNNReal ≤ r := by
      exact (Real.toNNReal_mono (min_le_right ..)).trans_eq (Real.toNNReal_coe)
    exact measurable_const.div (hE _ he)
  have hc (ω) : Continuous (fun u => Q u ω) :=
    (continuous_density hWc hf η σ a ω).comp (continuous_id.min continuous_const)
  have hI : Measurable[F t] (fun ω => ∫ u in Ioc (0 : ℝ) r, Q u ω) := by
    let _ : MeasurableSpace Ω := F t
    exact (StronglyMeasurable.integral_prod_left (f := Q)
      (measurable_uncurry_of_continuous_of_measurable hc hQ).stronglyMeasurable).measurable
  have he : started W f η σ a x t = fun ω => factor W η σ a ω r *
      (x + ∫ u in Ioc (0 : ℝ) r, Q u ω) := by
    funext ω
    rw [started_factor, remaining, intervalIntegral.integral_of_le r.coe_nonneg]
    have hi : (∫ u in Ioc (0 : ℝ) r, f (a + u) / factor W η σ a ω u) =
        ∫ u in Ioc (0 : ℝ) r, Q u ω := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u hu
      simp only [Q, min_eq_left hu.2]
    exact congrArg (fun v => factor W η σ a ω r * (x + v)) hi
  rw [he]
  exact (hE r (Real.toNNReal_coe).le).mul (measurable_const.add hI)

/-- The started process is progressive in the original filtration whenever the driver
is adapted with continuous paths and the input is continuous. -/
theorem started_progressive (hWc : ∀ ω, Continuous (W · ω)) (hWF : Adapted F W)
    (hf : Continuous f) (η σ : ℝ) (a : ℝ≥0) (x : ℝ) : IsProgressive F (started W f η σ a x) :=
  (started_adapted hWc hWF hf η σ a x).stronglyAdapted.isStronglyProgressive_of_continuous
    (started_continuous hWc hf η σ a x) |>.isProgressive

private theorem shifted_second [IsProbabilityMeasure P] (hW : IsPreBrownianReal W P)
    (hWc : ∀ ω, Continuous (W · ω))
    (hWF : Adapted F W) (hf : Continuous f) (hf0 : ∀ s, 0 ≤ s → 0 ≤ f s)
    (hx : 0 < x) (η σ : ℝ) (a t : ℝ≥0) :
    (∫⁻ ω, ‖started W f η σ a x t ω‖ₑ ^ 2 ∂P) = ENNReal.ofReal
      (multVariance σ η x (fun s => f (a + s)) (t - a : ℝ≥0) +
        meanCurve η x (fun s => f (a + s)) (t - a : ℝ≥0) ^ 2) := by
  let U := fun s ω => W (a + s) ω - W a ω
  let g := fun s : ℝ => f (a + s)
  have hg : Continuous g := hf.comp (continuous_const.add continuous_id)
  have hg0 (s) (hs : 0 ≤ s) : 0 ≤ g s := hf0 _ (add_nonneg a.coe_nonneg hs)
  have hm (t : ℝ≥0) : Measurable (W t) := (hWF t).mono (F.le t) le_rfl
  have hu (s) : Measurable (U s) := (hm _).sub (hm _)
  have hc (ω : Ω) : Continuous (U · ω) :=
    ((hWc ω).comp (continuous_const.add continuous_id)).sub continuous_const
  obtain ⟨hL, hv⟩ := variance_multPath (σ := σ) (η := η) (hW.shift a) hu hc hg hg0 hx.le (t - a)
  rw [variance_eq_sub hL, integral_multPath (hW.shift a) hu hc hg hg0 hx.le (t - a)] at hv
  simp only [Pi.pow_apply] at hv
  simp only [started, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [← ofReal_integral_eq_lintegral_ofReal hL.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
  exact congrArg ENNReal.ofReal (sub_eq_iff_eq_add.mp hv)

/-- On a probability space, for an adapted pre-Brownian driver with continuous
paths, continuous input nonnegative on `[0,∞)` and `x > 0`, the integrand `σ C`
of the started process has finite integrated second moment on every finite horizon. -/
theorem started_energy [IsProbabilityMeasure P] (hW : IsPreBrownianReal W P)
    (hWc : ∀ ω, Continuous (W · ω)) (hWF : Adapted F W) (hf : Continuous f)
    (hf0 : ∀ s, 0 ≤ s → 0 ≤ f s) (hx : 0 < x) (η σ : ℝ) (a t : ℝ≥0) :
    integrandDist P (fun s ω => σ * started W f η σ a x s ω) (fun _ _ => 0) t ≠ ⊤ := by
  let g := fun s : ℝ => f (a + s)
  let v := fun s => multVariance σ η x g s + meanCurve η x g s ^ 2
  have hg : Continuous g := hf.comp (continuous_const.add continuous_id)
  have hv : Continuous v := continuous_iff_continuousAt.2 fun r =>
    ((multSecondMoment_ode hg σ η x).2.1 r).continuousAt
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (t : ℝ))).bddAbove_image hv.continuousOn
  let X := fun s ω => σ * started W f η σ a x s ω
  have hp : IsProgressive F X :=
    (isProgressive_const F σ).mul (started_progressive hWc hWF hf η σ a x)
  have hm := ((IsProgressive.measurable_toNNReal hp).sub
    (IsProgressive.measurable_toNNReal (isProgressive_const F (0 : ℝ)))).eNorm.pow_const 2
  have he : integrandDist P X (fun _ _ => 0) t =
      ∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ ω, ‖X s.toNNReal ω - 0‖ₑ ^ 2 ∂P :=
    lintegral_lintegral_swap (hm.comp measurable_swap).aemeasurable
  change integrandDist P X (fun _ _ => 0) t ≠ ⊤
  rw [he]
  apply ne_top_of_le_ne_top (b := (‖σ‖ₑ ^ 2 * ENNReal.ofReal M) * (t : ℝ≥0∞)) (by finiteness)
  calc
    _ ≤ ∫⁻ _s in Ioc (0 : ℝ) t, ‖σ‖ₑ ^ 2 * ENNReal.ofReal M := by
      apply setLIntegral_mono' measurableSet_Ioc
      intro s hs
      have hs' : s.toNNReal ≤ t :=
        (Real.toNNReal_mono hs.2).trans_eq Real.toNNReal_coe
      have hr : s.toNNReal - a ≤ t := (tsub_le_self ..).trans hs'
      simp only [X, sub_zero, eNorm_mul, mul_pow]
      rw [lintegral_const_mul' _ _ (by finiteness), shifted_second hW hWc hWF hf hf0 hx η σ a]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hM ⟨_,
        ⟨(s.toNNReal - a).coe_nonneg, NNReal.coe_le_coe.mpr hr⟩, rfl⟩)) _
    _ = _ := by simp [Real.volume_Ioc]

/-- On a probability space, for an adapted pre-Brownian driver with continuous
paths, continuous input nonnegative on `[0,∞)` and `x > 0`, the process `σ C`
is Itô-approximable on every finite horizon in the original filtration. -/
theorem started_approximable [IsProbabilityMeasure P] (hW : IsPreBrownianReal W P)
    (hWc : ∀ ω, Continuous (W · ω)) (hWF : Adapted F W) (hf : Continuous f)
    (hf0 : ∀ s, 0 ≤ s → 0 ≤ f s) (hx : 0 < x) (η σ : ℝ) (a t : ℝ≥0) :
    IsItoApproximable P F (fun s ω => σ * started W f η σ a x s ω) t := by
  apply isItoApproximable_of_isProgressive
    ((isProgressive_const F σ).mul (started_progressive hWc hWF hf η σ a x)) t
  simpa only [integrandDist, sub_zero] using started_energy hW hWc hWF hf hf0 hx η σ a t

/-- Logarithm of the explicit started process, with real time projected onto the
nonnegative reals. -/
def logPath (W : ℝ≥0 → Ω → ℝ) (f : ℝ → ℝ) (η σ : ℝ) (a : ℝ≥0) (x : ℝ) (ω : Ω) (s : ℝ) :=
  log (started W f η σ a x s.toNNReal ω)

/-- At the start, the log path has value `log x`. -/
theorem logPath_start (W : ℝ≥0 → Ω → ℝ) (f : ℝ → ℝ) (η σ : ℝ) (a : ℝ≥0) (x : ℝ) (ω : Ω) :
    logPath W f η σ a x ω a = log x := by
  rw [logPath, Real.toNNReal_coe, started_before le_rfl]

/-- For a continuous input and an adapted driver with continuous paths, the log
path at real time `s` is measurable in the filtration at `s.toNNReal`. -/
theorem logPath_adapted (hWc : ∀ ω, Continuous (W · ω)) (hWF : Adapted F W)
    (hf : Continuous f) (η σ : ℝ) (a : ℝ≥0) (x : ℝ) (s : ℝ) :
    Measurable[F s.toNNReal] (fun ω => logPath W f η σ a x ω s) :=
  ((started_adapted hWc hWF hf η σ a x) s.toNNReal).log

private theorem absolute_factor (W : ℝ≥0 → Ω → ℝ) (f : ℝ → ℝ) (η σ : ℝ) (a : ℝ≥0)
    (x : ℝ) (ω : Ω) {s : ℝ} (hs : (a : ℝ) ≤ s) :
    started W f η σ a x s.toNNReal ω =
      exp (σ * (W s.toNNReal ω - W a ω) - (η + σ ^ 2 / 2) * (s - a)) *
        remaining W f η σ a x ω (s - a) := by
  have hsa : a ≤ s.toNNReal :=
    (show (a : ℝ).toNNReal = a from Real.toNNReal_coe).symm.le.trans (Real.toNNReal_mono hs)
  rw [started_factor, NNReal.coe_sub hsa, Real.coe_toNNReal _ (a.coe_nonneg.trans hs)]
  have he : a + (s - a).toNNReal = s.toNNReal := by
    apply NNReal.coe_inj.mp
    rw [NNReal.coe_add, Real.coe_toNNReal _ (sub_nonneg.mpr hs),
      Real.coe_toNNReal s (a.coe_nonneg.trans hs)]
    ring
  rw [factor, he]

private theorem remaining_pos (hf0 : ∀ s, 0 ≤ s → 0 ≤ f s) (hx : 0 < x)
    (W : ℝ≥0 → Ω → ℝ) (η σ : ℝ) (a : ℝ≥0) (ω : Ω) {s : ℝ} (hs : (a : ℝ) ≤ s) :
    0 < remaining W f η σ a x ω (s - a) := by
  have h := started_pos hf0 hx W η σ a s.toNNReal ω
  rw [absolute_factor W f η σ a x ω hs] at h
  exact pos_of_mul_pos_right h (exp_pos _).le

private theorem remainder_deriv (hWc : ∀ ω, Continuous (W · ω)) (hf : Continuous f)
    (hf0 : ∀ s, 0 ≤ s → 0 ≤ f s) (hx : 0 < x) (η σ : ℝ) (a : ℝ≥0) (ω : Ω)
    {s : ℝ} (hs : (a : ℝ) ≤ s) :
    HasDerivAt (fun t : ℝ => log (remaining W f η σ a x ω (t - a)) - (η + σ ^ 2 / 2) * (t - a))
      (logDrift f η σ s (logPath W f η σ a x ω s)) s := by
  have h := continuous_density hWc hf η σ a ω
  have hd := intervalIntegral.integral_hasDerivAt_right
    (h.intervalIntegrable 0 (s - a)) h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  have he : HasDerivAt (remaining W f η σ a x ω)
      (f (a + (s - a)) / factor W η σ a ω (s - a)) (s - a) := hd.const_add x
  have ds := (hasDerivAt_id' s).sub_const (a : ℝ)
  have hR := remaining_pos hf0 hx W η σ a ω hs
  have H := ((he.log hR.ne').comp s ds).sub (ds.const_mul (η + σ ^ 2 / 2))
  have hsa : a ≤ s.toNNReal :=
    (show (a : ℝ).toNNReal = a from Real.toNNReal_coe).symm.le.trans (Real.toNNReal_mono hs)
  have hF : 0 < factor W η σ a ω (s - a) := exp_pos _
  convert H using 1
  · rfl
  · rw [logDrift, logPath, Real.exp_neg, Real.exp_log (started_pos hf0 hx W η σ a s.toNNReal ω),
      started_factor, NNReal.coe_sub hsa, Real.coe_toNNReal s (a.coe_nonneg.trans hs)]
    simp only [add_sub_cancel, mul_one]
    field_simp
    ring

/-- With positive initial level, nonnegative continuous input, and continuous driving
paths, the logarithm of the started path has increments `σ ΔW + ∫ logDrift` between
all times in `[a,T]`. The assertion holds for each outcome and every horizon. -/
theorem logPath_driven (hWc : ∀ ω, Continuous (W · ω)) (hf : Continuous f)
    (hf0 : ∀ s, 0 ≤ s → 0 ≤ f s) (hx : 0 < x) (η σ : ℝ) (a T : ℝ≥0) (ω : Ω) :
    Driven T a σ (logPath W f η σ a x ω) (fun t => W t.toNNReal ω)
      (fun t => logDrift f η σ t (logPath W f η σ a x ω t)) := by
  have hc : Continuous (logPath W f η σ a x ω) :=
    ((started_continuous hWc hf η σ a x ω).comp continuous_real_toNNReal).log
      (fun t => (started_pos hf0 hx W η σ a t.toNNReal ω).ne')
  have hb : Continuous (fun t => logDrift f η σ t (logPath W f η σ a x ω t)) :=
    ((hf.mul hc.neg.rexp).sub continuous_const).sub continuous_const
  refine ⟨hc, (hWc ω).comp continuous_real_toNNReal, hb, ?_⟩
  intro s hs t ht
  let L := fun q : ℝ => log (remaining W f η σ a x ω (q - a)) - (η + σ ^ 2 / 2) * (q - a)
  have eq (q : ℝ) (hq : (a : ℝ) ≤ q) :
      logPath W f η σ a x ω q = σ * (W q.toNNReal ω - W a ω) + L q := by
    rw [logPath, absolute_factor W f η σ a x ω hq,
      Real.log_mul (exp_pos _).ne' (remaining_pos hf0 hx W η σ a ω hq).ne', Real.log_exp]
    unfold L
    ring
  have hd (q) (hq : q ∈ uIcc s t) :
      HasDerivAt L (logDrift f η σ q (logPath W f η σ a x ω q)) q := by
    rw [uIcc_of_le ht.1] at hq
    exact remainder_deriv hWc hf hf0 hx η σ a ω (hs.1.trans hq.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hb.intervalIntegrable s t),
    eq t (hs.1.trans ht.1), eq s hs.1]
  ring

end

end Domains.Biology.CancerGenomics.DetectionDelay
