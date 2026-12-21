/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Chemistry.ExitAgeDistribution
public import PhyslibExt.FluidDynamics.LaminarFlowPorts
public import Mathlib.Probability.CDF

import MathlibExt.Probability.Distributions.ParetoTail
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Exit-age law of laminar pipe flow without diffusion -/

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace WantedExt.Chemistry

-- Both weightings use the same Jacobian, including the vanishing derivative on the axis.
private lemma pipeRadius_map {R : ℝ} (hR : 0 < R) (w : ℝ → ℝ) :
    let S := fun r : ℝ => r ^ 2 / R ^ 2
    ((volume.restrict (Ico 0 R)).withDensity
      (fun r => ENNReal.ofReal (w (S r) * (2 * r / R ^ 2)))).map S =
      (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun s => ENNReal.ofReal (w s)) := by
  intro S
  have hc : Continuous S := by unfold S; fun_prop
  have hm : StrictMonoOn S (Icc 0 R) := by
    intro x hx y _ hxy
    exact div_lt_div_of_pos_right (pow_lt_pow_left₀ hxy hx.1 (by decide)) (by positivity)
  have him : S '' Icc 0 R = Icc 0 1 := by
    rw [ContinuousOn.image_Icc_of_monotoneOn hR.le hc.continuousOn hm.monotoneOn]
    simp [S, hR.ne']
  ext b hb
  have hb' := hc.measurable hb
  rw [restrict_Ico_eq_restrict_Icc, Measure.map_apply hc.measurable hb,
    withDensity_apply _ hb', withDensity_apply _ hb, Measure.restrict_restrict hb',
    Measure.restrict_restrict hb, ← him, ← image_preimage_inter]
  have hd : ∀ r ∈ S ⁻¹' b ∩ Icc 0 R,
      HasDerivWithinAt S (2 * r / R ^ 2) (S ⁻¹' b ∩ Icc 0 R) r := by
    intro r _
    apply HasDerivAt.hasDerivWithinAt
    simpa [S] using (hasDerivAt_pow 2 r).div_const (R ^ 2)
  rw [lintegral_image_eq_lintegral_abs_deriv_mul (hb'.inter measurableSet_Icc) hd
    (hm.injOn.mono inter_subset_right)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (hb'.inter measurableSet_Icc)] with r hr
  have hn : 0 ≤ 2 * r / R ^ 2 := by have := hr.2.1; positivity
  rw [abs_of_nonneg hn, mul_comm (w _), ENNReal.ofReal_mul hn]

-- Multiplying the shape-two Pareto density by time yields τ times the shape-one density.
private lemma pipeDensity_integrals {τ : ℝ} (hτ : 0 < τ) :
    let E := fun t : ℝ => if τ / 2 < t then τ ^ 2 / (2 * t ^ 3) else 0
    let ν : Measure ℝ := volume.restrict (Ici 0)
    Integrable E ν ∧ (∫ t, E t ∂ν) = 1 ∧
      (∀ t : ℝ, (if t < τ / 2 then 0 else 1 - τ ^ 2 / (4 * t ^ 2)) =
        ∫ s in Icc 0 t, E s) ∧
      Integrable (fun t => t * E t) ν ∧ (∫ t, t * E t ∂ν) = τ := by
  intro E ν
  have hc : 0 < τ / 2 := half_pos hτ
  have hsub : Ioi (τ / 2) ⊆ Ici 0 := fun _ hx => (hc.trans hx).le
  have he : E = (Ioi (τ / 2)).indicator (paretoPDFReal (τ / 2) 2) := by
    funext x
    by_cases h : τ / 2 < x
    · have hx := hc.trans h
      rw [indicator_of_mem (show x ∈ Ioi (τ / 2) from h), paretoPDFReal, ite_eq_left h.le,
        Real.rpow_neg hx.le]
      norm_num [E, h, Real.rpow_ofNat]
      ring
    · simp [E, indicator, h]
  have hm : (fun t => t * E t) =
      (Ioi (τ / 2)).indicator (fun t => τ * paretoPDFReal (τ / 2) 1 t) := by
    funext x
    by_cases h : τ / 2 < x
    · have hx := hc.trans h
      rw [indicator_of_mem (show x ∈ Ioi (τ / 2) from h), paretoPDFReal, ite_eq_left h.le,
        Real.rpow_neg hx.le]
      norm_num [E, h, Real.rpow_ofNat]
      field_simp
    · simp [E, indicator, h]
  have hi : Integrable E ν := by
    rw [he]
    exact ((integrable_paretoPDFReal hc two_pos).integrableOn.integrable_indicator
      measurableSet_Ioi).restrict
  have htotal : (∫ t, E t ∂ν) = 1 := by
    unfold ν
    rw [he, integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict_of_subset hsub, integral_Ioi_paretoPDFReal hc two_pos le_rfl,
      div_self hc.ne', Real.one_rpow]
  refine ⟨hi, htotal, ?_, ?_, ?_⟩
  · intro t
    split_ifs with ht
    · symm
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro x hx
      exact ite_eq_right (not_lt.mpr (hx.2.trans ht.le))
    · have ht' := le_of_not_gt ht
      have hpos := hc.trans_le ht'
      have hadd := integral_add_compl (s := Iic t) measurableSet_Iic hi
      rw [htotal, compl_Iic] at hadd
      unfold ν at hadd
      rw [Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ici,
        Measure.restrict_restrict_of_subset (show Ioi t ⊆ Ici 0 from
          fun _ hx => (hpos.trans hx).le), he, setIntegral_indicator measurableSet_Ioi,
        setIntegral_indicator measurableSet_Ioi, inter_eq_self_of_subset_left (Ioi_subset_Ioi ht'),
        integral_Ioi_paretoPDFReal hc two_pos ht', Real.rpow_neg (by positivity),
        Real.rpow_two] at hadd
      rw [he, setIntegral_indicator measurableSet_Ioi]
      rw [show ((t / (τ / 2)) ^ 2)⁻¹ = τ ^ 2 / (4 * t ^ 2) by field_simp; ring] at hadd
      linarith
  · rw [hm]
    exact (((integrable_paretoPDFReal hc one_pos).const_mul τ).integrableOn.integrable_indicator
      measurableSet_Ioi).restrict
  · rw [hm, integral_indicator measurableSet_Ioi]
    unfold ν
    rw [Measure.restrict_restrict_of_subset hsub, integral_const_mul,
      integral_Ioi_paretoPDFReal hc one_pos le_rfl, div_self hc.ne', Real.one_rpow, mul_one]

-- Below the first arrival the preimage is null; thereafter it is an initial segment
-- in the squared radius. This argument does not distinguish flow from area weighting.
private lemma pipeTime_cdf {R c : ℝ} {T S a w : ℝ → ℝ} {M : Measure ℝ}
    (hT : Measurable T) (hS : Measurable S) (hsupp : ∀ᵐ r ∂M, r ∈ Ico 0 R)
    (hmin : ∀ r ∈ Ico 0 R, c ≤ T r)
    (hcut : ∀ t, c ≤ t → ∀ r ∈ Ico 0 R, T r ≤ t ↔ S r ≤ a t)
    (ha : ∀ t, c ≤ t → a t ≤ 1)
    (hmap : M.map S = (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun s => ENNReal.ofReal (w s)))
    (hw : Continuous w) (hn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ w s)
    (hone : (∫ s in Icc (0 : ℝ) 1, w s) = 1) :
    IsProbabilityMeasure M ∧ IsProbabilityMeasure (M.map T) ∧
      ∀ t, cdf (M.map T) t = if t < c then 0 else ∫ s in Icc 0 (a t), w s := by
  have hp : IsProbabilityMeasure M := by
    constructor
    have he : M univ = M.map S univ := by rw [Measure.map_apply hS .univ, preimage_univ]
    rw [he, hmap, withDensity_apply _ .univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hw.integrableOn_Icc)
        (ae_restrict_of_forall_mem measurableSet_Icc hn), hone, ENNReal.ofReal_one]
  have hp' : IsProbabilityMeasure (M.map T) := by
    constructor
    rw [Measure.map_apply hT .univ, preimage_univ, measure_univ]
  refine ⟨hp, hp', fun t => ?_⟩
  rw [cdf_eq_real, measureReal_def, Measure.map_apply hT measurableSet_Iic]
  split_ifs with ht
  · have he : T ⁻¹' Iic t =ᵐ[M] (∅ : Set ℝ) := by
      filter_upwards [hsupp] with r hr
      simp [not_le.mpr (ht.trans_le (hmin r hr))]
    rw [measure_congr he, measure_empty, ENNReal.toReal_zero]
  · have ht' := le_of_not_gt ht
    have he : T ⁻¹' Iic t =ᵐ[M] S ⁻¹' Iic (a t) := by
      filter_upwards [hsupp] with r hr
      exact hcut t ht' r hr
    have hi : Iic (a t) ∩ Icc 0 1 = Icc 0 (a t) := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Icc]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans (ha t ht')⟩⟩
    rw [measure_congr he, ← Measure.map_apply hS measurableSet_Iic, hmap,
      withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, hi]
    exact (integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Icc
      fun x hx => hn x ⟨hx.1, hx.2.trans (ha t ht')⟩) hw.aestronglyMeasurable).symm

set_option maxHeartbeats 600000 in
-- The single target combines the profile, two pushforwards and both moment calculations.
/-- **Exit-age law of laminar pipe flow without diffusion.** For a straight circular pipe of
radius `R > 0` and length `L > 0` carrying steady, fully developed Poiseuille flow with
cross-sectional mean axial velocity `U > 0`, identified with the existing pipe flow by `hU`
(instantiate with `FlowCoordinateBernoulli.pipeMeanVelocity_eq`, so `U = G * R ^ 2 / (8 * μ)`),
the axial velocity at radius `r` is `u r = 2 * U * (1 - r ^ 2 / R ^ 2)`. The fastest material,
on the axis, travels at twice the mean velocity and first emerges after half the nominal
residence time `τ = L / U`; travel times near the wall are unbounded, and the zero-speed wall
itself carries no flow.

With a uniform tracer concentration in an instantaneous inlet pulse and no axial or transverse
diffusion, each fluid element stays on its streamline, so the flow-weighted exit-time
distribution is the pushforward of flow fractions along the travel-time map `T r = L / u r`:
`outletFlow` weights radius `r` by the ring flow `2 * π * r * u r`, its normalization `P` is
the entering-flow fraction, and the exit-age law `μm = P.map T` is the probability measure of
`MathlibExt.Chemistry.exitAgeDistribution_steadyFlow` for this `outletFlow` and `T`, with `E`
as its ordinary density. For `t ≥ τ / 2` a streamline has exited by `t` exactly when
`r ^ 2 / R ^ 2 ≤ 1 - τ / (2 * t)`, and with `s = r ^ 2 / R ^ 2` each ring contributes the
fraction `2 * (1 - s)` of the entering flow: the normalized flow pushed along `s` has density
`w`, and the flow density at `r` is `w (r ^ 2 / R ^ 2)` times the Jacobian `2 * r / R ^ 2`.
Its cumulative law is `F t = 0` below `τ / 2` and `1 - τ ^ 2 / (4 * t ^ 2)` above: both the
flow-weighted exited fraction and the integral of `w` give `F`. One density version is `0`
below `τ / 2` and `τ ^ 2 / (2 * t ^ 3)` above, with the value at the cutoff immaterial (it
differs from the closed version only on the null singleton `{τ / 2}`). Its mean is `τ`, both
as the integral of `t * E t` and as the mean of the exit-age law `μm`. Uniform area weighting
gives the different law `1 - τ / (2 * t)`, derived here as the pushforward of the area
fraction along the same travel times.

Travel times are stated on `Ico 0 R`, excluding the never-exiting wall; integrability of `E`
and `t * E t`, omitted by the terse page, is stated explicitly.

Sources:
- H. S. Fogler, *Elements of Chemical Reaction Engineering*, 5th ed.,
[Chapter 16, Residence Time Distributions of Chemical Reactors](https://websites.umich.edu/~elements/5e/16chap/Fogler_Web_Ch16.pdf),
§16.4.3, Laminar-Flow Reactor, and Figure 16-9 (not read; unverified). -/
public theorem laminarPipe_exitAge {μ R : ℝ} (G U L z : ℝ)
    (hμ : 0 < μ) (hR : 0 < R) (hL : 0 < L) (hUpos : 0 < U)
    (hU : FlowCoordinateBernoulli.pipeMeanVelocity G μ R z = U) :
    let τ : ℝ := L / U
    let u : ℝ → ℝ := fun r => FlowCoordinateBernoulli.pipePoiseuilleVelocity G μ R
      (FlowCoordinateBernoulli.crossSectionPoint z (r, 0)) 2
    let T : ℝ → ℝ := fun r => L / u r
    let outletFlow : Measure ℝ :=
      (volume.restrict (Ico 0 R)).withDensity
        (fun r => ENNReal.ofReal (2 * Real.pi * r * u r))
    let P : Measure ℝ := (outletFlow univ)⁻¹ • outletFlow
    let flowFrac : Measure ℝ := (volume.restrict (Ico 0 R)).withDensity
      (fun r => ENNReal.ofReal (u r * 2 * r / (R ^ 2 * U)))
    let areaFrac : Measure ℝ := (volume.restrict (Ico 0 R)).withDensity
      (fun r => ENNReal.ofReal (2 * r / R ^ 2))
    let μm : Measure ℝ := P.map T
    let w : ℝ → ℝ := fun s => 2 * (1 - s)
    let a : ℝ → ℝ := fun t => 1 - τ / (2 * t)
    let F : ℝ → ℝ := fun t => if t < τ / 2 then 0 else 1 - τ ^ 2 / (4 * t ^ 2)
    let E : ℝ → ℝ := fun t => if τ / 2 < t then τ ^ 2 / (2 * t ^ 3) else 0
    let Farea : ℝ → ℝ := fun t => if t < τ / 2 then 0 else 1 - τ / (2 * t)
    let ν : Measure ℝ := volume.restrict (Ici 0)
    (∀ r ∈ Icc 0 R, u r = 2 * U * (1 - r ^ 2 / R ^ 2)) ∧
      (u 0 = 2 * U ∧ L / u 0 = τ / 2 ∧ ∀ r ∈ Icc 0 R, u r ≤ 2 * U) ∧
      (u R = 0 ∧ w 1 = 0) ∧
      (∀ r ∈ Ico 0 R, 0 < u r) ∧
      (∀ t : ℝ, τ / 2 ≤ t → ∀ r ∈ Ico 0 R, T r ≤ t ↔ r ^ 2 / R ^ 2 ≤ a t) ∧
      (∀ B : ℝ, ∃ r ∈ Ico 0 R, B < T r) ∧
      (outletFlow univ).toReal = Real.pi * R ^ 2 * U ∧
      (P = flowFrac ∧ IsProbabilityMeasure P) ∧
      (∀ r ∈ Ico 0 R,
        u r * 2 * r / (R ^ 2 * U) = w (r ^ 2 / R ^ 2) * (2 * r / R ^ 2)) ∧
      (flowFrac.map (fun r => r ^ 2 / R ^ 2) =
        (volume.restrict (Icc (0 : ℝ) 1)).withDensity
          (fun s => ENNReal.ofReal (w s))) ∧
      (∀ t : ℝ, τ / 2 ≤ t →
        F t = ∫ r in {q ∈ Ico 0 R | T q ≤ t}, u r * 2 * r / (R ^ 2 * U)) ∧
      (∀ t : ℝ, τ / 2 ≤ t → F t = ∫ s in Icc 0 (a t), w s) ∧
      ((∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ w s) ∧ (∫ s in Icc (0 : ℝ) 1, w s) = 1) ∧
      ((∀ t : ℝ, τ / 2 < t → E t = τ ^ 2 / (2 * t ^ 3)) ∧
        (∀ t : ℝ, t < τ / 2 → E t = 0)) ∧
      (Integrable E ν ∧ (∫ t in Ici 0, E t) = 1 ∧
        ∀ t : ℝ, 0 ≤ t → F t = ∫ s in Icc 0 t, E s) ∧
      (E =ᵐ[ν] fun t => if τ / 2 ≤ t then τ ^ 2 / (2 * t ^ 3) else 0) ∧
      (Integrable (fun t => t * E t) ν ∧ (∫ t in Ici 0, t * E t) = τ) ∧
      (IsProbabilityMeasure μm ∧ (cdf μm : ℝ → ℝ) = F ∧
        μm = ν.withDensity (fun t => ENNReal.ofReal (E t)) ∧ (∫ t, t ∂μm) = τ) ∧
      (IsProbabilityMeasure areaFrac ∧ (cdf (areaFrac.map T) : ℝ → ℝ) = Farea) ∧
      (∀ t : ℝ, τ / 2 < t → Farea t < F t) := by
  intro τ u T outletFlow P flowFrac areaFrac μm w a F E Farea ν
  let S := fun r : ℝ => r ^ 2 / R ^ 2
  have hτ : 0 < τ := div_pos hL hUpos
  have hc := half_pos hτ
  have hS : Measurable S := by unfold S; fun_prop
  have hu (r : ℝ) : u r = 2 * U * (1 - S r) := by
    rw [FlowCoordinateBernoulli.pipeMeanVelocity_eq hμ hR] at hU
    simp [u, S, FlowCoordinateBernoulli.pipePoiseuilleVelocity,
      FlowCoordinateBernoulli.crossSectionPoint, ← hU]
    field_simp
    ring
  have hucont : Continuous u := by simp_rw [funext hu]; unfold S; fun_prop
  have hT : Measurable T := measurable_const.div hucont.measurable
  have hwall : u R = 0 := by simp [hu, S, hR.ne']
  have hmax (r : ℝ) : u r ≤ 2 * U := by
    rw [hu]
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by unfold S; positivity))
  have hpos (r) (hr : r ∈ Ico 0 R) : 0 < u r := by
    rw [hu]
    have hlt : S r < 1 := (div_lt_one (by positivity)).mpr
      (pow_lt_pow_left₀ hr.2 hr.1 (by decide))
    exact mul_pos (by positivity) (sub_pos.mpr hlt)
  have hmin (r) (hr : r ∈ Ico 0 R) : τ / 2 ≤ T r := by
    rw [show τ / 2 = L / (2 * U) by unfold τ; ring]
    exact div_le_div_of_nonneg_left hL.le (hpos r hr) (hmax r)
  have hcut (t : ℝ) (ht : τ / 2 ≤ t) (r) (hr : r ∈ Ico 0 R) : T r ≤ t ↔ S r ≤ a t := by
    have ht0 := hc.trans_le ht
    unfold T a τ
    rw [div_le_iff₀ (hpos r hr), hu, le_sub_comm, div_le_iff₀ (by positivity),
      div_le_iff₀ hUpos]
    ring_nf
  have ha (t : ℝ) (ht : τ / 2 ≤ t) : a t ∈ Icc (0 : ℝ) 1 := by
    have ht0 := hc.trans_le ht
    exact ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith)),
      sub_le_self _ (by positivity)⟩
  have hunb (B : ℝ) : ∃ r ∈ Ico 0 R, B < T r := by
    have hlim : Tendsto (fun r => B * u r) (𝓝[<] R) (𝓝 0) := by
      simpa [hwall] using (hucont.const_mul B).continuousWithinAt (x := R) (s := Iio R)
        |>.tendsto
    obtain ⟨r, hr, hb⟩ := ((eventually_mem_set.mpr (Ico_mem_nhdsLT hR)).and
      (hlim.eventually (gt_mem_nhds hL))).exists
    exact ⟨r, hr, (lt_div_iff₀ (hpos r hr)).mpr hb⟩
  -- The ring primitive is also the CDF expressed in the squared-radius coordinate.
  have hw : Continuous w := by unfold w; fun_prop
  have hn (s) (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ w s :=
    mul_nonneg zero_le_two (sub_nonneg.mpr hs.2)
  have hwint (b : ℝ) (hb : 0 ≤ b) : (∫ s in Icc 0 b, w s) = 1 - (1 - b) ^ 2 := by
    have hd : ∀ s ∈ uIcc 0 b, HasDerivAt (fun x : ℝ => 2 * x - x ^ 2) (w s) s := by
      intro s _
      convert ((hasDerivAt_id' s).const_mul 2).sub (hasDerivAt_pow 2 s) using 1
      simp [w]
      ring
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hw.intervalIntegrable _ _)]
    ring
  have hone : (∫ s in Icc (0 : ℝ) 1, w s) = 1 := by simp [hwint 1 zero_le_one]
  have hFint (t : ℝ) (ht : τ / 2 ≤ t) : F t = ∫ s in Icc 0 (a t), w s := by
    rw [hwint _ (ha t ht).1]
    simp only [F, ite_eq_right (not_lt.mpr ht), a]
    ring
  have hjac (r : ℝ) : u r * 2 * r / (R ^ 2 * U) = w (S r) * (2 * r / R ^ 2) := by
    rw [hu]
    unfold w
    field_simp
  have hmap : flowFrac.map S = (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun s => ENNReal.ofReal (w s)) := by
    unfold flowFrac
    simp_rw [hjac]
    exact pipeRadius_map hR w
  have harea : areaFrac.map S = (volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun _ => ENNReal.ofReal 1) := by
    simpa only [one_mul] using pipeRadius_map hR (fun _ => 1)
  have hsupp (f : ℝ → ENNReal) : ∀ᵐ r ∂(volume.restrict (Ico 0 R)).withDensity f, r ∈ Ico 0 R :=
    (withDensity_absolutelyContinuous _ f).ae_le (ae_restrict_mem measurableSet_Ico)
  have htime := pipeTime_cdf hT hS (M := flowFrac) (hsupp _) hmin hcut
    (fun t ht => (ha t ht).2) hmap hw hn hone
  obtain ⟨hp, hpT, hcdf⟩ := htime
  have hFlow : (cdf (flowFrac.map T) : ℝ → ℝ) = F := by
    funext t
    rw [hcdf]
    split_ifs with ht
    · exact (ite_eq_left ht).symm
    · exact (hFint t (le_of_not_gt ht)).symm
  obtain ⟨hpA, _, hcdfA⟩ := pipeTime_cdf hT hS (M := areaFrac) (hsupp _) hmin hcut
    (fun t ht => (ha t ht).2) harea continuous_const (fun _ _ => zero_le_one)
    (by simp [Real.volume_real_Icc])
  have hArea : (cdf (areaFrac.map T) : ℝ → ℝ) = Farea := by
    funext t
    rw [hcdfA]
    unfold Farea
    split_ifs with ht
    · rfl
    · simp [Real.volume_real_Icc, max_eq_left (ha t (le_of_not_gt ht)).1, a]
  -- The total flow is the scale factor between the physical and fractional measures.
  let Q := Real.pi * R ^ 2 * U
  have hQ : 0 < Q := by unfold Q; positivity
  have hout : outletFlow = ENNReal.ofReal Q • flowFrac := by
    unfold flowFrac outletFlow
    rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    apply withDensity_congr_ae
    filter_upwards with r
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul hQ.le]
    congr 1
    unfold Q
    field_simp
  have hmass : outletFlow univ = ENNReal.ofReal Q := by
    rw [hout, smul_apply, measure_univ, smul_eq_mul, mul_one]
  have hP : P = flowFrac := by
    unfold P
    rw [hmass, hout, smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hQ).ne'
      ENNReal.ofReal_ne_top, one_smul]
  have hrint (t : ℝ) : F t = ∫ r in {q ∈ Ico 0 R | T q ≤ t}, u r * 2 * r / (R ^ 2 * U) := by
    rw [← hFlow, cdf_eq_real, measureReal_def, Measure.map_apply hT measurableSet_Iic]
    unfold flowFrac
    rw [withDensity_apply _ (hT measurableSet_Iic),
      Measure.restrict_restrict (hT measurableSet_Iic), inter_comm]
    symm
    apply integral_eq_lintegral_of_nonneg_ae
    · filter_upwards [ae_restrict_mem (measurableSet_Ico.inter (hT measurableSet_Iic))] with r hr
      have := hpos r hr.1
      have := hr.1.1
      change 0 ≤ u r * 2 * r / (R ^ 2 * U)
      positivity
    · exact (((hucont.mul continuous_const).mul continuous_id).div_const _).aestronglyMeasurable
  -- Identify the time measure by all its initial segments, including negative times.
  obtain ⟨hi, htotal, hinit, hmi, hmean⟩ := pipeDensity_integrals hτ
  have hEn (t : ℝ) : 0 ≤ E t := by
    unfold E
    split_ifs with ht
    · have := hc.trans ht
      positivity
    · exact le_rfl
  have hμm : μm = flowFrac.map T := by unfold μm; rw [hP]
  have hprob : IsProbabilityMeasure μm := hμm.symm ▸ hpT
  have hcdfm : (cdf μm : ℝ → ℝ) = F := by rw [hμm, hFlow]
  have hlaw : μm = ν.withDensity (fun t => ENNReal.ofReal (E t)) := by
    apply Measure.ext_of_Iic
    intro t
    rw [← ofReal_cdf μm, hcdfm, withDensity_apply _ measurableSet_Iic,
      ← ofReal_integral_eq_lintegral_ofReal (hi.restrict) (ae_of_all _ hEn)]
    rw [Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ici]
    exact congrArg ENNReal.ofReal (hinit t)
  have hmoment : (∫ t, t ∂μm) = τ := by
    have hmeas : Measurable E := Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
    rw [hlaw, integral_withDensity_eq_integral_toReal_smul hmeas.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (hEn _), smul_eq_mul, mul_comm (E _)]
    exact hmean
  refine ⟨fun r _ => hu r, ⟨by simp [hu, S], ?_, fun r _ => hmax r⟩, ⟨hwall, by simp [w]⟩,
    hpos, hcut, hunb, by rw [hmass, ENNReal.toReal_ofReal hQ.le], ⟨hP, hP.symm ▸ hp⟩,
    fun r _ => hjac r, hmap, fun t _ => hrint t, hFint, ⟨hn, hone⟩,
    ⟨fun _ ht => ite_eq_left ht, fun _ ht => ite_eq_right (not_lt.mpr ht.le)⟩,
    ⟨hi, htotal, fun t _ => hinit t⟩, ?_, ⟨hmi, hmean⟩, ⟨hprob, hcdfm, hlaw, hmoment⟩,
    ⟨hpA, hArea⟩, ?_⟩
  · simp only [hu, S]
    unfold τ
    ring
  · apply ae_restrict_of_ae
    have hne : ∀ᵐ t : ℝ, t ≠ τ / 2 := by simp [ae_iff]
    filter_upwards [hne] with t ht
    simp [E, le_iff_lt_or_eq, Ne.symm ht]
  · intro t ht
    have ht0 := hc.trans ht
    have hp' : 0 < τ / (2 * t) := by positivity
    have hl : τ / (2 * t) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    simp only [Farea, F, ite_eq_right (not_lt.mpr ht.le)]
    rw [show τ ^ 2 / (4 * t ^ 2) = (τ / (2 * t)) ^ 2 by ring]
    exact sub_lt_sub_left (by nlinarith) _

end WantedExt.Chemistry
