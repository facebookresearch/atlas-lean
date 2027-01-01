/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CyclicDiffusionCriterion.Control
public import Domains.Biology.CyclicDiffusionCriterion.Kernel
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lagged residuals of the Markov property

Residuals separated by at least the lag have zero covariance. In the square of an integral
only a strip of width twice the lag contributes. Fourth powers as observation times make the
resulting exceptional probabilities summable and the error between observations sublinear.
-/

noncomputable section

namespace WantedExt.Biology.StochasticRockPaperScissorsWanted

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal

variable {d : KolmogorovData} {P : Kernel State Trajectory}

/-- The transition average of a bounded continuous payoff at lag `s`. -/
@[expose] public def forecast (P : Kernel State Trajectory) (s : ℝ≥0)
    (f : BoundedContinuousFunction State ℝ) (x : State) : ℝ := ∫ y, f y ∂transition P s x

/-- For a Markov path kernel the absolute transition average is at most the payoff norm,
by `BoundedContinuousFunction.norm_integral_le_norm`. -/
public theorem forecast_bound [IsMarkovKernel P] (s : ℝ≥0) (f : BoundedContinuousFunction State ℝ)
    (x : State) : |forecast P s f x| ≤ ‖f‖ := by
  simpa only [forecast, Real.norm_eq_abs] using f.norm_integral_le_norm (transition P s x)

/-- The integral of the difference between the value one lag later and the transition
average at the current state, up to time `t`. -/
@[expose] public def lagError (P : Kernel State Trajectory) (s : ℝ≥0)
    (f : BoundedContinuousFunction State ℝ) (ω : Trajectory) (t : ℝ≥0) : ℝ :=
  ∫ r in (0 : ℝ)..(t : ℝ), f (ω (r.toNNReal + s)) - forecast P s f (ω r.toNNReal)

private theorem decorrelation (hp : IsKolmogorovDiffusion d P) (s : ℝ≥0)
    (f : BoundedContinuousFunction State ℝ) (x : State) (t u : ℝ≥0) (h : t + s ≤ u) :
    (∫ ω, (f (ω (t + s)) - forecast P s f (ω t)) *
      (f (ω (u + s)) - forecast P s f (ω u)) ∂P x) = 0 := by
  have := hp.probability
  let k := fun ω : Trajectory => f (ω (t + s)) - forecast P s f (ω t)
  let g := fun ω : Trajectory => f (ω (u + s))
  let z := fun ω : Trajectory => forecast P s f (ω u)
  have ht : t ≤ u := (le_add_of_nonneg_right bot_le).trans h
  have hf := f.continuous.measurable
  have hq : Measurable (forecast P s f) := (hp.feller s f).measurable
  have hk : Measurable[trajectoryFiltration u] k :=
    (hf.comp ((adapted_eval _).mono (trajectoryFiltration.mono h) le_rfl)).sub
      (hq.comp ((adapted_eval _).mono (trajectoryFiltration.mono ht) le_rfl))
  have hb : ∀ᵐ ω ∂P x, ‖k ω‖ ≤ 2 * ‖f‖ := .of_forall fun ω =>
    (abs_sub _ _).trans ((add_le_add (f.norm_coe_le_norm _) (forecast_bound s f _)).trans_eq
      (two_mul _).symm)
  have hm := (hk.mono (trajectoryFiltration.le u) le_rfl).aestronglyMeasurable (μ := P x)
  have ig : Integrable g (P x) := Integrable.of_bound
    (hf.comp (continuous_eval_const _).measurable).aestronglyMeasurable ‖f‖
    (.of_forall fun _ => f.norm_coe_le_norm _)
  have iz : Integrable z (P x) := integrable_condExp.congr (hp.markov x u s f)
  have i₁ := ig.bdd_mul hm hb
  have i₂ := iz.bdd_mul hm hb
  have he := condExp_mul_of_stronglyMeasurable_left hk.stronglyMeasurable i₁ ig
  change (∫ ω, k ω * (g ω - z ω) ∂P x) = 0
  simp only [mul_sub]
  rw [integral_sub i₁ i₂, sub_eq_zero]
  change (∫ ω, (k * g) ω ∂P x) = _
  rw [← integral_condExp (trajectoryFiltration.le u), integral_congr_ae he]
  refine integral_congr_ae ?_
  filter_upwards [hp.markov x u s f] with ω hω
  exact congrArg (k ω * ·) hω

private theorem strip {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [BorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {B s : ℝ}
    (hs : 0 ≤ s) (hb : 0 ≤ B) (F : ℝ → Ω → ℝ) (hc : Continuous (Function.uncurry F))
    (hf : ∀ t ω, |F t ω| ≤ B)
    (hz : ∀ r t : ℝ, 0 ≤ r → 0 ≤ t → r + s ≤ t → (∫ ω, F r ω * F t ω ∂μ) = 0)
    (T : ℝ) (ht : 0 ≤ T) :
    let I := fun ω => ∫ r in (0 : ℝ)..T, F r ω
    Integrable (fun ω => I ω ^ 2) μ ∧ (∫ ω, I ω ^ 2 ∂μ) ≤ 2 * s * B ^ 2 * T := by
  intro I
  let ν := volume.restrict (Ioc (0 : ℝ) T)
  have : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hi : Continuous I := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun ω t => F t ω) (hc.comp continuous_swap) _ _
  have hbI (ω) : ‖I ω‖ ≤ B * T := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B)
      (fun t _ => hf t ω)).trans_eq ?_
    rw [sub_zero, abs_of_nonneg ht]
  have hI := Integrable.of_bound (μ := μ) (hi.pow 2).aestronglyMeasurable
    ((B * T) ^ 2) (.of_forall fun ω => by rw [Pi.pow_apply, norm_pow]; gcongr; exact hbI ω)
  refine ⟨hI, ?_⟩
  have e (ω) : I ω = ∫ r, F r ω ∂ν := intervalIntegral.integral_of_le ht
  let G := fun t ω => F t ω * I ω
  have iG : Integrable (Function.uncurry G) (ν.prod μ) := by
    refine Integrable.of_bound (hc.mul (hi.comp continuous_snd)).aestronglyMeasurable
      (B * (B * T)) (.of_forall fun p => ?_)
    simp only [Function.uncurry, G, norm_mul]
    exact mul_le_mul (hf _ _) (hbI _) (norm_nonneg _) hb
  have sub (t : ℝ) (ht' : 0 ≤ t) : ‖∫ ω, G t ω ∂μ‖ ≤ 2 * s * B ^ 2 := by
    let H := fun r ω => F t ω * F r ω
    have c : Continuous (F t) := hc.comp (show Continuous (fun ω => (t, ω)) by fun_prop)
    have bh (r ω) : ‖H r ω‖ ≤ B ^ 2 := by
      unfold H
      rw [norm_mul, pow_two]
      exact mul_le_mul (hf _ _) (hf _ _) (abs_nonneg _) hb
    have iH : Integrable (Function.uncurry H) (ν.prod μ) := Integrable.of_bound
      ((c.comp continuous_snd).mul hc).aestronglyMeasurable (B ^ 2)
      (.of_forall fun p => bh p.1 p.2)
    have ge (ω) : G t ω = ∫ r, H r ω ∂ν := by
      simp only [H, integral_const_mul, G, e]
    simp_rw [ge]
    rw [← integral_integral_swap iH]
    let J := Icc (t - s) (t + s)
    have im : Integrable (J.indicator fun _ => B ^ 2) volume := by
      apply (integrable_indicator_iff measurableSet_Icc).mpr
      exact integrableOn_const isCompact_Icc.measure_lt_top.ne
    refine (norm_integral_le_of_norm_le (im.mono_measure
      (show ν ≤ volume from Measure.restrict_le_self)) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      by_cases h : r ∈ J
      · rw [indicator_of_mem h]
        exact (norm_integral_le_of_norm_le_const (.of_forall (bh r))).trans_eq (by simp)
      rw [indicator_of_notMem h]
      have hg : (∫ ω, H r ω ∂μ) = 0 := by
        by_cases hrt : r + s ≤ t
        · simpa only [H, mul_comm] using hz r t hr.1.le ht' hrt
        · exact hz t r ht' hr.1.le (by unfold J at h; simp only [mem_Icc] at h; grind)
      rw [hg, norm_zero]
    · refine (integral_mono_measure (show ν ≤ volume from Measure.restrict_le_self)
        (.of_forall fun _ => indicator_nonneg (fun _ _ => sq_nonneg _) _) im).trans_eq ?_
      rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith),
        smul_eq_mul]
      ring
  have eq (ω) : I ω ^ 2 = ∫ t, G t ω ∂ν := by
    unfold G
    rw [integral_mul_const, ← e ω, pow_two]
  simp_rw [eq]
  rw [← integral_integral_swap iG]
  refine (le_abs_self _).trans ((norm_integral_le_of_norm_le_const (C := 2 * s * B ^ 2)
    (f := fun t => ∫ ω, G t ω ∂μ) (μ := ν) ?_).trans_eq ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht' using sub t ht'.1.le
  · simp only [ν, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal ht]

/-- For every lag and bounded continuous payoff, the lagged residual of a Kolmogorov
diffusion is uniformly sublinear outside sets of arbitrarily small probability, uniformly
over all initial states. -/
public theorem typical_lag (hp : IsKolmogorovDiffusion d P) (s : ℝ≥0)
    (f : BoundedContinuousFunction State ℝ) (A : Set State) :
    Typical P A (fun G => Sublinear G (lagError P s f)) := by
  have := hp.probability
  let B := 2 * ‖f‖
  let F (r : ℝ) (ω : Trajectory) := f (ω (r.toNNReal + s)) - forecast P s f (ω r.toNNReal)
  have hc : Continuous (Function.uncurry F) := by
    have h : Continuous (forecast P s f) := hp.feller s f
    unfold Function.uncurry F
    fun_prop
  have hb (r ω) : |F r ω| ≤ B := by
    exact (abs_sub _ _).trans ((add_le_add (f.norm_coe_le_norm _) (forecast_bound s f _)).trans_eq
      (two_mul _).symm)
  have hB : 0 ≤ B := by unfold B; positivity
  refine typical_quartic (D := 2 * s * B ^ 2) (by positivity) (L := 4 * B) (by positivity)
    (fun n r => {ω | r ^ 2 ≤ lagError P s f ω ((n : ℝ≥0) ^ 4) ^ 2}) ?_ ?_
  · intro x _ n hn r hr
    have he := strip (P x) s.coe_nonneg hB F hc hb (by
      intro v w hv hw h
      exact decorrelation hp s f x v.toNNReal w.toNNReal (by
        rw [← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal _ hv, Real.coe_toNNReal _ hw]
        exact h)) (n ^ 4) (by positivity)
    simp only [lagError, NNReal.coe_pow, NNReal.coe_natCast]
    exact (mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => sq_nonneg _) he.1 _).trans he.2
  · intro n hn r hr ω he t ht ht'
    let T := (n : ℝ≥0) ^ 4
    have e : |lagError P s f ω T| ≤ r := by
      have h : lagError P s f ω T ^ 2 < r ^ 2 := lt_of_not_ge he
      exact le_of_sq_le_sq (by simpa using h.le) hr.le
    have hl : (T : ℝ) - t ≤ 4 * (n : ℝ) ^ 3 := by
      have h₁ : ((n - 1 : ℕ) : ℝ) ^ 4 ≤ (t : ℝ) := by exact_mod_cast ht'
      have h₂ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
      rw [Nat.cast_sub hn, Nat.cast_one] at h₁
      simp only [T, NNReal.coe_pow, NNReal.coe_natCast]
      nlinarith [sq_nonneg ((n : ℝ) - 1)]
    have hh := (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (t : ℝ)) (b := (T : ℝ)) (f := fun u => F u ω) (C := B) (fun r _ => hb r ω))
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht))] at hh
    have cf : Continuous (fun s => F s ω) := hc.comp (continuous_id.prodMk continuous_const)
    have eq : lagError P s f ω t = lagError P s f ω T -
        ∫ u in (t : ℝ)..(T : ℝ), F u ω := by
      apply eq_sub_of_add_eq
      exact intervalIntegral.integral_add_adjacent_intervals (cf.intervalIntegrable _ _)
        (cf.intervalIntegrable _ _)
    rw [eq]
    exact (abs_sub _ _).trans (add_le_add e (hh.trans (by
      linarith [mul_le_mul_of_nonneg_left hl hB])))

end WantedExt.Biology.StochasticRockPaperScissorsWanted
