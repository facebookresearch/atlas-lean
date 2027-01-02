/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Herglotz–Wiechert seismic velocity inversion

For an increasing modified slowness, the delay time has a fixed-domain integral:
`Real.sqrt` vanishes below the turning radius. A two-sided integrable bound on its
secants gives the Benndorf relation without differentiating the distance. Integrating
the Abel kernel first in ray parameter gives the logarithm of the radius ratio.
Secant slopes of the travel-time curve then identify the ray parameters even when
the inverse of the distance is not differentiable.
-/

open Filter Set MeasureTheory Topology
open Real (arcosh)

namespace WantedExt.EarthScience.SeismicElectromagneticInverseTheoryWanted

noncomputable section

/-- For modified slowness $\eta$, inner radius $r_0$, surface radius $R$ and ray parameter $p$,
define the turning radius by
$r_p = \inf\{r \in [r_0,R] : p < \eta(s) \text{ for every } s \in (r,R]\}$.
The test excludes $r$ itself and includes the surface when $r < R$.

This definition is total: the real `sInf` of the empty set is zero, so $r_p = 0$ if $R < r_0$.
In the Herglotz–Wiechert setting, $0 < r_0 < R$ and $\eta(r) = r/v(r)$ for a positive wave
speed $v$, with $\eta$ of class $C^1$ and $\eta' > 0$ on $[r_0,R]$. For $\eta(r_0) < p < \eta(R)$
this is the unique radius in $(r_0,R)$ where $\eta(r_p) = p$. -/
@[expose] public def turningRadius (η : ℝ → ℝ) (r₀ R p : ℝ) : ℝ :=
  sInf {r : ℝ | r ∈ Icc r₀ R ∧ ∀ s ∈ Ioc r R, p < η s}

/-- For modified slowness $\eta$, inner radius $r_0$, surface radius $R$ and ray parameter $p$,
let $r_p$ be `turningRadius` for these data. Define the epicentral distance by
$\Delta(p) = 2 \int_{r_p}^{R} \frac{p}{r\sqrt{\eta(r)^2-p^2}}\,dr$.

For arbitrary inputs, `Real.sqrt` is zero on nonpositive arguments, division by zero gives
zero, and the interval integral is zero if the integrand is not interval integrable.

In the Herglotz–Wiechert setting, $0 < r_0 < R$ and $\eta(r) = r/v(r)$ for a positive wave
speed $v$, with $\eta$ of class $C^1$ and $\eta' > 0$ on $[r_0,R]$. For $\eta(r_0) < p < \eta(R)$
the integral converges and $\Delta(p)$ is the angular distance in radians for both legs of the
ray. -/
@[expose] public def epicentralDistance (η : ℝ → ℝ) (r₀ R p : ℝ) : ℝ :=
  2 * ∫ r in turningRadius η r₀ R p..R, p / (r * Real.sqrt (η r ^ 2 - p ^ 2))

/-- For modified slowness $\eta$, inner radius $r_0$, surface radius $R$ and ray parameter $p$,
let $r_p$ be `turningRadius` for these data. Define the travel time by
$T(p) = 2 \int_{r_p}^{R} \frac{\eta(r)^2}{r\sqrt{\eta(r)^2-p^2}}\,dr$.

For arbitrary inputs, `Real.sqrt` is zero on nonpositive arguments, division by zero gives
zero, and the interval integral is zero if the integrand is not interval integrable.

In the Herglotz–Wiechert setting, $0 < r_0 < R$ and $\eta(r) = r/v(r)$ for a positive wave
speed $v$, with $\eta$ of class $C^1$ and $\eta' > 0$ on $[r_0,R]$. For $\eta(r_0) < p < \eta(R)$
the integral converges and $T(p)$ is the travel time from the surface to the turning radius
and back. -/
@[expose] public def travelTime (η : ℝ → ℝ) (r₀ R p : ℝ) : ℝ :=
  2 * ∫ r in turningRadius η r₀ R p..R, η r ^ 2 / (r * Real.sqrt (η r ^ 2 - p ^ 2))

/-! ## The turning point and the radial singularity -/

private structure Profile (η : ℝ → ℝ) (a b : ℝ) : Prop where
  base : 0 < a
  lt : a < b
  pos : ∀ r ∈ Icc a b, 0 < η r
  smooth : ContDiffOn ℝ 1 η (Icc a b)
  slope : ∀ r ∈ Icc a b, 0 < derivWithin η (Icc a b) r

namespace Profile

variable {η : ℝ → ℝ} {a b p : ℝ} (H : Profile η a b)

include H

private lemma mono : StrictMonoOn η (Icc a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc a b) H.smooth.continuousOn ?_
  rw [interior_Icc]
  intro r hr
  rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]
  exact H.slope r (Ioo_subset_Icc_self hr)

private lemma ray_pos (hp : p ∈ Ioo (η a) (η b)) : 0 < p :=
  (H.pos a (left_mem_Icc.mpr H.lt.le)).trans hp.1

private lemma turn_eq {r : ℝ} (hr : r ∈ Icc a b) : turningRadius η a b (η r) = r := by
  apply IsLeast.csInf_eq
  refine ⟨⟨hr, fun s hs => H.mono hr ⟨hr.1.trans hs.1.le, hs.2⟩ hs.1⟩, ?_⟩
  intro s hs
  exact le_of_not_gt fun h => (lt_irrefl _ (hs.2 r ⟨h, hr.2⟩))

private lemma turn (hp : p ∈ Ioo (η a) (η b)) :
    turningRadius η a b p ∈ Ioo a b ∧ η (turningRadius η a b p) = p := by
  obtain ⟨r, hr, rfl⟩ := intermediate_value_Ioo H.lt.le H.smooth.continuousOn hp
  rw [H.turn_eq (Ioo_subset_Icc_self hr)]
  exact ⟨hr, rfl⟩

private lemma radial (hp : p ∈ Ioo (η a) (η b)) (f : ℝ → ℝ) {c : ℝ}
    (hc : c ∈ Icc a (turningRadius η a b p)) :
    (∫ r in turningRadius η a b p..b, f r / (r * Real.sqrt (η r ^ 2 - p ^ 2))) =
      ∫ r in Ioc c b, f r / (r * Real.sqrt (η r ^ 2 - p ^ 2)) := by
  obtain ⟨ht, he⟩ := H.turn hp
  rw [intervalIntegral.integral_of_le ht.2.le]
  symm
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
    (Ioc_subset_Ioc_left hc.2) ?_
  rintro r ⟨hr, hn⟩
  have hr' : r ∈ Icc a b := ⟨hc.1.trans hr.1.le, hr.2⟩
  have hle : η r ≤ p := (H.mono.monotoneOn hr' (Ioo_subset_Icc_self ht)
    (le_of_not_gt fun h => hn ⟨h, hr.2⟩)).trans_eq he
  have hsq : η r ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ (H.pos r hr').le hle 2
  have h : η r ^ 2 - p ^ 2 ≤ 0 := by linarith only [hsq]
  simp [Real.sqrt_eq_zero_of_nonpos h]

-- The derivative of the signed square root on each side of the turning point
-- has one sign. The fundamental theorem therefore gives absolute integrability.
private lemma majorant (hp : p ∈ Ioo (η a) (η b)) :
    IntegrableOn (fun r => 1 / (r * Real.sqrt |η r ^ 2 - p ^ 2|)) (Ioc a b) := by
  let t := turningRadius η a b p
  obtain ⟨ht, he⟩ := H.turn hp
  have ht' : t ∈ Icc a b := Ioo_subset_Icc_self ht
  let d := derivWithin η (Icc a b)
  let k := fun r => η r * d r / Real.sqrt |η r ^ 2 - p ^ 2|
  have hd (r : ℝ) (hr : r ∈ Ioo a b) : HasDerivAt η (d r) r := by
    have h := Icc_mem_nhds hr.1 hr.2
    exact (H.smooth.differentiableOn one_ne_zero r
      (Ioo_subset_Icc_self hr)).hasDerivWithinAt.hasDerivAt h
  have kn (r : ℝ) (hr : r ∈ Icc a b) : 0 ≤ k r :=
    div_nonneg (mul_nonneg (H.pos _ hr).le (H.slope _ hr).le) (Real.sqrt_nonneg _)
  have hleft : IntegrableOn k (Ioc a t) := by
    refine intervalIntegral.integrableOn_deriv_of_nonneg
      (g := fun r => -Real.sqrt (p ^ 2 - η r ^ 2))
      (((continuousOn_const.sub ((H.smooth.continuousOn.mono
        (Icc_subset_Icc_right ht'.2)).pow 2)).sqrt).neg) ?_
      (fun r hr => kn r ⟨hr.1.le, hr.2.le.trans ht'.2⟩)
    intro r hr
    have hr' : r ∈ Ioo a b := ⟨hr.1, hr.2.trans_le ht'.2⟩
    have hrp := (H.mono (Ioo_subset_Icc_self hr') ht' hr.2).trans_eq he
    have hs := pow_lt_pow_left₀ hrp (H.pos r (Ioo_subset_Icc_self hr')).le (by decide : 2 ≠ 0)
    have hn : 0 < p ^ 2 - η r ^ 2 := by linarith only [hs]
    dsimp [k]
    rw [abs_sub_comm, abs_of_pos hn]
    convert ((((hd r hr').pow 2).const_sub (p ^ 2)).sqrt hn.ne').neg using 1
    simp only [Pi.pow_apply]
    ring
  have hright : IntegrableOn k (Ioc t b) := by
    refine intervalIntegral.integrableOn_deriv_of_nonneg
      (g := fun r => Real.sqrt (η r ^ 2 - p ^ 2))
      ((((H.smooth.continuousOn.mono (Icc_subset_Icc_left ht'.1)).pow 2).sub
        continuousOn_const).sqrt) ?_ (fun r hr => kn r ⟨ht'.1.trans hr.1.le, hr.2.le⟩)
    intro r hr
    have hr' : r ∈ Ioo a b := ⟨ht'.1.trans_lt hr.1, hr.2⟩
    have hpr := he.symm.trans_lt (H.mono ht' (Ioo_subset_Icc_self hr') hr.1)
    have hs := pow_lt_pow_left₀ hpr (H.ray_pos hp).le (by decide : 2 ≠ 0)
    have hn : 0 < η r ^ 2 - p ^ 2 := by linarith only [hs]
    dsimp [k]
    rw [abs_of_pos hn]
    convert (((hd r hr').pow 2).sub (hasDerivAt_const r (p ^ 2))).sqrt hn.ne' using 1
    simp
    ring
  have hk : IntervalIntegrable k volume a b :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht'.1).2 hleft).trans
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht'.2).2 hright)
  have hc : ContinuousOn (fun r => 1 / (r * (η r * d r))) (uIcc a b) := by
    rw [uIcc_of_le H.lt.le]
    exact continuousOn_const.div (continuousOn_id.mul (H.smooth.continuousOn.mul
      (H.smooth.continuousOn_derivWithin (uniqueDiffOn_Icc H.lt) le_rfl))) fun r hr =>
        (mul_pos (H.base.trans_le hr.1) (mul_pos (H.pos _ hr) (H.slope _ hr))).ne'
  refine (hk.continuousOn_mul hc).1.congr_fun ?_ measurableSet_Ioc
  intro r hr
  have hr' := Ioc_subset_Icc_self hr
  have hη := H.pos r hr'
  have h' : 0 < d r := H.slope r hr'
  dsimp [k]
  rw [div_mul_div_comm, mul_comm r (η r * d r), mul_assoc, mul_comm 1,
    mul_div_mul_left _ _ (mul_pos hη h').ne']

end Profile

/-! ## Differentiating the delay time -/

-- A secant based at `y` admits the same bound on either side of the cutoff at zero.
private lemma sqrt_secant (x y : ℝ) :
    |Real.sqrt x - Real.sqrt y| * Real.sqrt |y| ≤ |x - y| := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]
    calc
      _ ≤ |Real.sqrt x - Real.sqrt y| * (Real.sqrt x + Real.sqrt y) := by
        gcongr
        exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
      _ = |max x 0 - y| := by
        rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)),
          ← abs_mul, mul_comm, ← sq_sub_sq, Real.sq_sqrt', Real.sq_sqrt hy]
      _ ≤ _ := by
        rcases le_total 0 x with hx | hx
        · rw [max_eq_left hx]
        · rw [max_eq_right hx, abs_sub_comm 0, abs_sub_comm x]
          simp [abs_of_nonneg hy, abs_of_nonneg (show 0 ≤ y - x by linarith), hx]
  · have hx0 : |Real.sqrt x - 0| = Real.sqrt x := by simp
    rw [Real.sqrt_eq_zero_of_nonpos hy, abs_of_nonpos hy, hx0]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg (show 0 ≤ x - y by linarith)]
      nlinarith [Real.sq_sqrt hx, Real.sq_sqrt (neg_nonneg.mpr hy),
        sq_nonneg (Real.sqrt x - Real.sqrt (-y))]
    · rw [Real.sqrt_eq_zero_of_nonpos hx, zero_mul]
      exact abs_nonneg _

namespace Profile

variable {η : ℝ → ℝ} {a b p : ℝ} (H : Profile η a b)

include H

private lemma delay_int (q : ℝ) :
    IntegrableOn (fun r => Real.sqrt (η r ^ 2 - q ^ 2) / r) (Ioc a b) := by
  have hc : ContinuousOn (fun r => Real.sqrt (η r ^ 2 - q ^ 2) / r) (Icc a b) :=
    (((H.smooth.continuousOn.pow 2).sub continuousOn_const).sqrt).div continuousOn_id
      (fun _ hr => (H.base.trans_le hr.1).ne')
  exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private lemma delay (hp : p ∈ Ioo (η a) (η b)) :
    travelTime η a b p - p * epicentralDistance η a b p =
      2 * ∫ r in Ioc a b, Real.sqrt (η r ^ 2 - p ^ 2) / r := by
  have hc := left_mem_Icc.mpr (H.turn hp).1.1.le
  let D := fun r => p / (r * Real.sqrt (η r ^ 2 - p ^ 2))
  have hD : IntegrableOn D (Ioc a b) := by
    have hm := (H.smooth.continuousOn.mono Ioc_subset_Icc_self).aemeasurable
      (μ := volume) measurableSet_Ioc
    refine ((H.majorant hp).const_mul p).mono' ?_ ?_
    · unfold D
      apply AEMeasurable.aestronglyMeasurable
      fun_prop
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr0 := H.base.trans hr.1
    have hp0 := H.ray_pos hp
    dsimp [D]
    rw [abs_of_nonneg (by positivity), ← mul_div_assoc, mul_one]
    rcases le_total 0 (η r ^ 2 - p ^ 2) with h | h
    · rw [abs_of_nonneg h]
    · rw [Real.sqrt_eq_zero_of_nonpos h, mul_zero, div_zero]
      positivity
  rw [travelTime, epicentralDistance, H.radial hp (fun r => η r ^ 2) hc,
    H.radial hp (fun _ => p) hc, mul_left_comm p, ← mul_sub]
  congr 1
  symm
  rw [eq_sub_iff_add_eq, add_comm, ← integral_const_mul p,
    ← integral_add (hD.const_mul p) (H.delay_int p)]
  symm
  refine setIntegral_congr_fun measurableSet_Ioc ?_
  intro r hr
  have hr0 := H.base.trans hr.1
  dsimp [D]
  rcases lt_or_ge 0 (η r ^ 2 - p ^ 2) with h | h
  · have hs := Real.sqrt_pos.mpr h
    field_simp
    nlinarith [Real.sq_sqrt h.le]
  · simp [Real.sqrt_eq_zero_of_nonpos h]

private lemma benndorf (hp : p ∈ Ioo (η a) (η b)) :
    HasDerivAt (fun q => travelTime η a b q - q * epicentralDistance η a b q)
      (-epicentralDistance η a b p) p := by
  let F := fun q r => Real.sqrt (η r ^ 2 - q ^ 2) / r
  let D := fun r => -(p / (r * Real.sqrt (η r ^ 2 - p ^ 2)))
  have hae : ∀ᵐ r ∂volume.restrict (Ioc a b), η r ^ 2 - p ^ 2 ≠ 0 := by
    have hn : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ turningRadius η a b p := by
      simp [ae_iff]
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hn] with r hr hne
    intro h
    have he := (sq_eq_sq₀ (H.pos _ (Ioc_subset_Icc_self hr)).le (H.ray_pos hp).le).mp
      (by linarith only [h])
    exact hne (H.mono.injOn (Ioc_subset_Icc_self hr) (Ioo_subset_Icc_self (H.turn hp).1)
      (he.trans (H.turn hp).2.symm))
  have hd : HasDerivAt (fun q => ∫ r in Ioc a b, F q r) (∫ r in Ioc a b, D r) p := by
    rw [hasDerivAt_iff_tendsto_slope]
    have heq : _root_.slope (fun q => ∫ r in Ioc a b, F q r) p =
        fun q => ∫ r in Ioc a b, _root_.slope (fun s => F s r) p q := by
      funext q
      simp only [slope_def_field, integral_div, integral_sub (H.delay_int q) (H.delay_int p), F]
    rw [heq]
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      ((H.majorant hp).const_mul (2 * η b)) ?_
    · filter_upwards with q
      simp only [slope_def_field]
      exact (((H.delay_int q).sub (H.delay_int p)).div_const (q - p)).aestronglyMeasurable
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hp.1 hp.2),
        self_mem_nhdsWithin] with q hq hne
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hae] with r hr hs
      have hr0 := H.base.trans hr.1
      have hqp : 0 < |q - p| := abs_pos.mpr (by
        change q ≠ p at hne
        exact fun h => hne (by linarith only [h]))
      have hs' := Real.sqrt_pos.mpr (abs_pos.mpr hs)
      have hsum := add_pos (H.ray_pos hq) (H.ray_pos hp)
      rw [slope_def_field, Real.norm_eq_abs]
      dsimp [F]
      rw [div_sub_div_same, abs_div, abs_div, abs_of_pos hr0]
      have h := sqrt_secant (η r ^ 2 - q ^ 2) (η r ^ 2 - p ^ 2)
      rw [show η r ^ 2 - q ^ 2 - (η r ^ 2 - p ^ 2) = -(q - p) * (q + p) by ring,
        abs_mul, abs_neg, abs_of_pos hsum] at h
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left (add_le_add hq.2.le hp.2.le) hqp.le]
    · filter_upwards [hae] with r hs
      apply hasDerivAt_iff_tendsto_slope.mp
      dsimp [F, D]
      rcases lt_or_gt_of_ne hs with h | h
      · rw [Real.sqrt_eq_zero_of_nonpos h.le, mul_zero, div_zero, neg_zero]
        apply (hasDerivAt_const p (0 : ℝ)).congr_of_eventuallyEq
        have hc : Continuous (fun q : ℝ => η r ^ 2 - q ^ 2) := by fun_prop
        filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with q hq
        simp [Real.sqrt_eq_zero_of_nonpos (le_of_lt hq)]
      · convert (((((hasDerivAt_id' p).pow 2).const_sub (η r ^ 2)).sqrt hs).div_const r) using 1
        simp only [Pi.pow_apply]
        ring
  have h := hd.const_mul 2
  rw [show (∫ r in Ioc a b, D r) = -(epicentralDistance η a b p / 2) by
    rw [epicentralDistance, H.radial hp (fun _ => p) (left_mem_Icc.mpr (H.turn hp).1.1.le)]
    dsimp [D]
    rw [integral_neg]
    ring, show 2 * -(epicentralDistance η a b p / 2) = -epicentralDistance η a b p by ring] at h
  exact h.congr_of_eventuallyEq (by
    filter_upwards [Ioo_mem_nhds hp.1 hp.2] with q hq using H.delay hq)

end Profile

/-! ## The Abel kernel and inversion in ray parameter -/

-- The square of the parameter, rescaled to [-1,1], gives an arcsine primitive.
private lemma abel_kernel {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    (∫ p in u..v, 2 * p / Real.sqrt (v ^ 2 - p ^ 2) / Real.sqrt (p ^ 2 - u ^ 2)) =
      Real.pi := by
  let d := v ^ 2 - u ^ 2
  have hd : 0 < d := by
    unfold d
    nlinarith
  let z := fun p : ℝ => (2 * p ^ 2 - (v ^ 2 + u ^ 2)) / d
  let k := fun p : ℝ => 2 * p / Real.sqrt (v ^ 2 - p ^ 2) / Real.sqrt (p ^ 2 - u ^ 2)
  have hc : ContinuousOn (fun p => Real.arcsin (z p)) (Icc u v) := by
    unfold z
    fun_prop
  have hk (p : ℝ) (hp : p ∈ Ioo u v) : HasDerivAt (fun q => Real.arcsin (z q)) (k p) p := by
    have hp0 := hu.trans hp.1
    have ha : 0 < p ^ 2 - u ^ 2 := by nlinarith [hp.1]
    have hb : 0 < v ^ 2 - p ^ 2 := by nlinarith [hp.2]
    have hz : -1 < z p ∧ z p < 1 := by
      dsimp [z]
      rw [lt_div_iff₀ hd, div_lt_iff₀ hd]
      dsimp [d]
      constructor <;> linarith
    have hdz : HasDerivAt z (4 * p / d) p := by
      convert ((((hasDerivAt_id' p).pow 2).const_mul 2).sub
        (hasDerivAt_const p (v ^ 2 + u ^ 2))).div_const d using 1
      ring
    have hs : Real.sqrt (1 - z p ^ 2) =
        2 * Real.sqrt (v ^ 2 - p ^ 2) * Real.sqrt (p ^ 2 - u ^ 2) / d := by
      rw [show 1 - z p ^ 2 = 2 ^ 2 * (v ^ 2 - p ^ 2) * (p ^ 2 - u ^ 2) / d ^ 2 by
        dsimp [z]
        field_simp
        dsimp [d]
        ring, Real.sqrt_div' _ (sq_nonneg d), Real.sqrt_sq hd.le,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    convert (Real.hasDerivAt_arcsin hz.1.ne' hz.2.ne).comp p hdz using 1
    · rfl
    rw [hs]
    dsimp [k]
    field_simp
    norm_num
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hc hk (by
    intro p hp
    have := hu.trans hp.1
    unfold k
    positivity)
  have hu' : z u = -1 := by
    rw [show z u = -d / d by unfold z d; ring, neg_div, div_self hd.ne']
  have hv' : z v = 1 := by
    rw [show z v = d / d by unfold z d; ring, div_self hd.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv.le hc hk
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le huv.le).2 hi),
    hv', hu', Real.arcsin_neg_one, Real.arcsin_one]
  ring

namespace Profile

variable {η : ℝ → ℝ} {a b u : ℝ} (H : Profile η a b)

include H

private lemma inversion (hu : u ∈ Ioo (η a) (η b)) :
    Real.log (b / turningRadius η a b u) =
      (1 / Real.pi) * ∫ p in u..η b, epicentralDistance η a b p / Real.sqrt (p ^ 2 - u ^ 2) := by
  let t := turningRadius η a b u
  obtain ⟨ht, he⟩ := H.turn hu
  have ht0 : 0 < t := H.base.trans ht.1
  have hu0 := H.ray_pos hu
  let K := fun r p => 2 * (p / (r * Real.sqrt (η r ^ 2 - p ^ 2))) / Real.sqrt (p ^ 2 - u ^ 2)
  have inner (r : ℝ) (hr : r ∈ Ioc t b) : (∫ p in Ioc u (η b), K r p) = Real.pi / r := by
    have hr' : r ∈ Icc a b := ⟨ht.1.le.trans hr.1.le, hr.2⟩
    have hur := he.symm.trans_lt (H.mono (Ioo_subset_Icc_self ht) hr' hr.1)
    have hrb := H.mono.monotoneOn hr' (right_mem_Icc.mpr H.lt.le) hr.2
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      (Ioc_subset_Ioc_right hrb) (f := K r) (s := Ioc u (η r)) (by
        rintro p ⟨hp, hn⟩
        have h := le_of_not_gt fun h => hn ⟨hp.1, h.le⟩
        have hs := (sq_le_sq₀ (hu0.trans hur).le (hu0.trans hp.1).le).mpr h
        have hn : η r ^ 2 - p ^ 2 ≤ 0 := by linarith only [hs]
        simp [K, Real.sqrt_eq_zero_of_nonpos hn]),
      ← abel_kernel hu0 hur, intervalIntegral.integral_of_le hur.le, ← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioc ?_
    intro p _
    dsimp [K]
    ring
  have hi : Integrable (Function.uncurry K)
      ((volume.restrict (Ioc t b)).prod (volume.restrict (Ioc u (η b)))) := by
    refine (integrable_prod_iff ?_).2 ⟨?_, ?_⟩
    · rw [Measure.prod_restrict]
      have hc : ContinuousOn (fun x : ℝ × ℝ => η x.1) (Ioc t b ×ˢ Ioc u (η b)) :=
        H.smooth.continuousOn.comp continuous_fst.continuousOn
          (fun _ hx => ⟨ht.1.le.trans hx.1.1.le, hx.1.2⟩)
      have hc' : ContinuousOn (fun x : ℝ × ℝ => x.1 * Real.sqrt (η x.1 ^ 2 - x.2 ^ 2))
          (Ioc t b ×ˢ Ioc u (η b)) := continuous_fst.continuousOn.mul
            (((hc.pow 2).sub (continuous_snd.continuousOn.pow 2)).sqrt)
      have hm := hc'.aemeasurable (μ := (volume : Measure ℝ).prod (volume : Measure ℝ))
        (measurableSet_Ioc.prod measurableSet_Ioc)
      have hm' : Measurable (fun x : ℝ × ℝ => Real.sqrt (x.2 ^ 2 - u ^ 2)) := by fun_prop
      exact ((aemeasurable_const (b := (2 : ℝ))).mul
        (measurable_snd.aemeasurable.div hm) |>.div hm'.aemeasurable).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr0 := ht0.trans hr.1
      by_contra hn
      have h : Real.pi / r = 0 := (inner r hr).symm.trans (integral_undef hn)
      exact (div_pos Real.pi_pos hr0).ne' h
    · have hc : ContinuousOn (fun r => Real.pi / r) (Icc t b) :=
        continuousOn_const.div continuousOn_id (fun r hr => (ht0.trans_le hr.1).ne')
      refine (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun ?_ measurableSet_Ioc
      intro r hr
      change Real.pi / r = ∫ p in Ioc u (η b), ‖K r p‖
      rw [← inner r hr]
      refine setIntegral_congr_fun measurableSet_Ioc ?_
      intro p hp
      have hr0 := ht0.trans hr.1
      have hp0 := hu0.trans hp.1
      exact (Real.norm_of_nonneg (show 0 ≤ K r p by unfold K; positivity)).symm
  have hlog : (∫ r in Ioc t b, Real.pi / r) = Real.pi * Real.log (b / t) := by
    rw [← integral_inv (a := t) (b := b) (by
      rw [uIcc_of_le ht.2.le]
      exact fun h => ht0.not_ge h.1), intervalIntegral.integral_of_le ht.2.le,
      ← integral_const_mul]
    simp only [div_eq_mul_inv]
    rfl
  have hswap := integral_integral_swap hi
  rw [setIntegral_congr_fun measurableSet_Ioc (show EqOn (fun r => ∫ p in Ioc u (η b), K r p)
    (fun r => Real.pi / r) (Ioc t b) from fun r hr => inner r hr), hlog] at hswap
  rw [show Real.log (b / turningRadius η a b u) = 1 / Real.pi * (Real.pi * Real.log (b / t)) by
    dsimp [t]
    field_simp, hswap, intervalIntegral.integral_of_le hu.2.le,
    ← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := u) (b := η b))]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo ?_
  intro p hp
  have hp' : p ∈ Ioo (η a) (η b) := ⟨hu.1.trans hp.1, hp.2⟩
  have htp : t ≤ turningRadius η a b p := by
    apply (H.mono.le_iff_le (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self (H.turn hp').1)).mp
    rw [he, (H.turn hp').2]
    exact hp.1.le
  dsimp [K]
  rw [integral_div, integral_const_mul, epicentralDistance,
    H.radial hp' (fun _ => p) ⟨ht.1.le, htp⟩]

end Profile

/-! ## Inversion in epicentral distance -/

private lemma change_distance {a b u : ℝ} {D : ℝ → ℝ} (hu : u ∈ Ioo a b) (hu0 : 0 < u)
    (ha : StrictAntiOn D (Ioo a b)) (hc : ContDiffOn ℝ 1 D (Ioo a b)) (hb : D b = 0)
    (hl : Tendsto D (𝓝[<] b) (𝓝 0)) (P : ℝ → ℝ) (hP : ∀ p ∈ Ioo a b, P (D p) = p) :
    (∫ p in u..b, D p / Real.sqrt (p ^ 2 - u ^ 2)) =
      ∫ d in (0 : ℝ)..D u, arcosh (P d / u) := by
  let A := fun p => arcosh (p / u)
  let k := fun p => (Real.sqrt (p ^ 2 - u ^ 2))⁻¹
  have hsub : Ioo (min u b) (max u b) ⊆ Ioo a b := by
    rw [min_eq_left hu.2.le, max_eq_right hu.2.le]
    exact Ioo_subset_Ioo_left hu.1.le
  have hD : ContinuousOn D (uIcc u b) := by
    rw [uIcc_of_le hu.2.le]
    intro p hp
    rcases hp.2.eq_or_lt with h | h
    · subst p
      rw [← continuousWithinAt_sdiff_self, Icc_sdiff_right, ContinuousWithinAt, hb]
      exact hl.mono_left (nhdsWithin_mono _ Ico_subset_Iio_self)
    exact (hc.continuousOn.continuousAt (Ioo_mem_nhds (hu.1.trans_le hp.1) h)).continuousWithinAt
  have hd (p : ℝ) (hp : p ∈ Ioo (min u b) (max u b)) : HasDerivAt D (deriv D p) p :=
    ((hc.differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioo.mem_nhds (hsub hp))).hasDerivAt
  have hn (p : ℝ) (hp : p ∈ Ioo (min u b) (max u b)) : deriv D p ≤ 0 := by
    rw [← derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds (hsub hp))]
    exact ha.antitoneOn.derivWithin_nonpos
  have hi : IntervalIntegrable (deriv D) volume u b := by
    have h := intervalIntegral.intervalIntegrable_deriv_of_nonneg hD.neg
      (g' := -deriv D) (fun p hp => (hd p hp).neg) (fun p hp => neg_nonneg.mpr (hn p hp))
    simpa only [neg_neg] using h.neg
  have hA : ContinuousOn A (uIcc u b) := by
    rw [uIcc_of_le hu.2.le]
    exact Real.continuousOn_arcosh.comp (continuousOn_id.div_const u)
      (fun p hp => (one_le_div hu0).mpr hp.1)
  have hAk (p : ℝ) (hp : p ∈ Ioo (min u b) (max u b)) : HasDerivAt A (k p) p := by
    rw [min_eq_left hu.2.le, max_eq_right hu.2.le] at hp
    have h := Real.hasDerivAt_arcosh (x := p / u) ((one_lt_div hu0).mpr hp.1)
    change HasDerivAt (arcosh ∘ (fun q => q / u)) _ _
    convert h.comp p ((hasDerivAt_id' p).div_const u) using 1
    rw [show (p / u) ^ 2 - 1 = (p ^ 2 - u ^ 2) / u ^ 2 by field_simp,
      Real.sqrt_div' _ (sq_nonneg u), Real.sqrt_sq hu0.le]
    dsimp [k]
    field_simp
  have hki := intervalIntegral.intervalIntegrable_deriv_of_nonneg hA hAk
    (fun p _ => inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hs := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (g := fun d => arcosh (P d / u)) hD hd hn
  have he : (∫ p in u..b, A p * deriv D p) = ∫ d in D u..0, arcosh (P d / u) := by
    rw [hb] at hs
    rw [← hs]
    refine intervalIntegral.integral_congr_uIoo ?_
    intro p hp
    simp only [Function.comp_apply, hP p (hsub hp), A]
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hA hD hAk hd hki hi,
    intervalIntegral.integral_symm 0 (D u)] at he
  have huA : A u = 0 := by simp [A, div_self hu0.ne', Real.arcosh_zero]
  have he' : (∫ p in u..b, k p * D p) = ∫ d in (0 : ℝ)..D u, arcosh (P d / u) := by
    simpa [hb, huA] using he
  rw [← he']
  refine intervalIntegral.integral_congr ?_
  intro p _
  simp only [k, div_eq_mul_inv, mul_comm]

/-! ## Identifying the parameter from the unparametrised curve -/

-- No derivative of the distance is needed. Apply the mean value theorem to the
-- delay time, whose derivative is minus the distance, rather than to travel time.
private lemma secant_bounds {a b p q : ℝ} {D T : ℝ → ℝ}
    (ha : StrictAntiOn D (Ioo a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt (fun y => T y - y * D y) (-D x) x)
    (hp : p ∈ Ioo a b) (hq : q ∈ Ioo a b) (hpq : p < q) :
    p * (D p - D q) < T p - T q ∧ T p - T q < q * (D p - D q) := by
  have hs := Icc_subset_Ioo hp.1 hq.2
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope (fun y => T y - y * D y)
    (fun x => -D x) hpq (fun x hx => (hd x (hs hx)).continuousAt.continuousWithinAt)
    (fun x hx => hd x (hs (Ioo_subset_Icc_self hx)))
  have hc' := hs (Ioo_subset_Icc_self hc)
  have hpos : 0 < q - p := by linarith only [hpq]
  rw [eq_div_iff hpos.ne'] at he
  constructor
  · nlinarith only [he, mul_lt_mul_of_pos_left (ha hc' hq hc.2) hpos]
  · nlinarith only [he, mul_lt_mul_of_pos_left (ha hp hc' hc.1) hpos]

-- If the same point had a larger parameter on the second curve, we could move
-- a little to the right in the first parameter and obtain disjoint slope bounds.
private lemma parameter_le {a b c d p q : ℝ} {D T E U : ℝ → ℝ}
    (ha : StrictAntiOn D (Ioo a b)) (hb : StrictAntiOn E (Ioo c d))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt (fun y => T y - y * D y) (-D x) x)
    (he : ∀ x ∈ Ioo c d, HasDerivAt (fun y => U y - y * E y) (-E x) x)
    (hs : (fun x => (D x, T x)) '' Ioo a b ⊆ (fun x => (E x, U x)) '' Ioo c d)
    (hp : p ∈ Ioo a b) (hq : q ∈ Ioo c d) (hD : E q = D p) (hT : U q = T p) : q ≤ p := by
  by_contra! h
  obtain ⟨x, hpx, hx⟩ := exists_between (lt_min hp.2 h)
  have hx' : x ∈ Ioo a b := ⟨hp.1.trans hpx, (lt_min_iff.mp hx).1⟩
  obtain ⟨y, hy, hxy⟩ := hs (mem_image_of_mem _ hx')
  obtain ⟨hE, hU⟩ := Prod.mk.inj hxy
  have hqy : q < y := (hb.lt_iff_gt hy hq).mp (by rw [hE, hD]; exact ha hp hx' hpx)
  have hlow := (secant_bounds hb he hq hy hqy).1
  rw [hE, hU, hD, hT] at hlow
  have hpos : 0 < D p - D x := by linarith only [ha hp hx' hpx]
  exact (mul_lt_mul_of_pos_right (lt_min_iff.mp hx).2 hpos).asymm
    (hlow.trans (secant_bounds ha hd hp hx' hpx).2)

private lemma identify {a b c d : ℝ} {D T E U : ℝ → ℝ}
    (ha : StrictAntiOn D (Ioo a b)) (hb : StrictAntiOn E (Ioo c d))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt (fun y => T y - y * D y) (-D x) x)
    (he : ∀ x ∈ Ioo c d, HasDerivAt (fun y => U y - y * E y) (-E x) x)
    (hs : (fun x => (D x, T x)) '' Ioo a b = (fun x => (E x, U x)) '' Ioo c d) :
    ∀ p ∈ Ioo a b, p ∈ Ioo c d ∧ D p = E p := by
  intro p hp
  obtain ⟨q, hq, h⟩ := hs.subset (mem_image_of_mem _ hp)
  obtain ⟨hD, hT⟩ := Prod.mk.inj h
  have hqp := le_antisymm (parameter_le ha hb hd he hs.subset hp hq hD hT)
    (parameter_le hb ha he hd hs.symm.subset hq hp hD.symm hT.symm)
  subst q
  exact ⟨hq, hD.symm⟩

private lemma Profile.unique {a b : ℝ} {η ξ : ℝ → ℝ} (H : Profile η a b) (G : Profile ξ a b)
    (ha : StrictAntiOn (epicentralDistance η a b) (Ioo (η a) (η b)))
    (hb : StrictAntiOn (epicentralDistance ξ a b) (Ioo (ξ a) (ξ b)))
    (hs : (fun p => (epicentralDistance η a b p, travelTime η a b p)) '' Ioo (η a) (η b) =
      (fun p => (epicentralDistance ξ a b p, travelTime ξ a b p)) '' Ioo (ξ a) (ξ b)) :
    EqOn η ξ (Icc a b) := by
  have hd := identify ha hb (fun _ => H.benndorf) (fun _ => G.benndorf) hs
  have he := identify hb ha (fun _ => G.benndorf) (fun _ => H.benndorf) hs.symm
  have hi : Ioo (η a) (η b) = Ioo (ξ a) (ξ b) :=
    Subset.antisymm (fun p hp => (hd p hp).1) (fun p hp => (he p hp).1)
  have hl := left_mem_Icc.mpr H.lt.le
  have hr := right_mem_Icc.mpr H.lt.le
  have htop : η b = ξ b := by
    simpa only [csSup_Ioo (H.mono hl hr H.lt), csSup_Ioo (G.mono hl hr H.lt)]
      using congrArg sSup hi
  refine EqOn.of_subset_closure (s := Ioo a b) ?_ H.smooth.continuousOn G.smooth.continuousOn
    Ioo_subset_Icc_self (by rw [closure_Ioo H.lt.ne])
  intro r h
  have h' := Ioo_subset_Icc_self h
  have hp : η r ∈ Ioo (η a) (η b) := ⟨H.mono hl h' h.1, H.mono h' hr h.2⟩
  have hp' := (hd _ hp).1
  have hlog : Real.log (b / turningRadius η a b (η r)) =
      Real.log (b / turningRadius ξ a b (η r)) := by
    rw [H.inversion hp, G.inversion hp', ← htop]
    congr 1
    refine intervalIntegral.integral_congr_uIoo ?_
    rw [uIoo_of_le hp.2.le]
    intro p hq
    simp only [(hd p ⟨hp.1.trans hq.1, hq.2⟩).2]
  rw [H.turn_eq h'] at hlog
  have hr0 := H.base.trans h.1
  have ht0 := G.base.trans (G.turn hp').1.1
  have hb0 := H.base.trans H.lt
  rw [Real.log_div hb0.ne' hr0.ne', Real.log_div hb0.ne' ht0.ne'] at hlog
  have heq : r = turningRadius ξ a b (η r) :=
    Real.log_injOn_pos hr0 ht0 (by linarith only [hlog])
  exact (G.turn hp').2.symm.trans (congrArg ξ heq.symm)

/-- **Herglotz–Wiechert seismic velocity Abel inversion.**
Let $0 < r_0 < R$, let $v > 0$ on $[r_0, R]$ and $\eta(r) = r/v(r)$ with
$\eta \in C^1$ and $\eta' > 0$ on $[r_0, R]$ (no low-velocity zone). For a ray parameter $p$, the
turning radius is $r_p = \inf\{r \in [r_0, R] : \eta(s) > p \text{ for all } s \in (r, R]\}$, the
epicentral distance (in radians) is
$\Delta(p) = 2 \int_{r_p}^{R} \frac{p}{r \sqrt{\eta(r)^2 - p^2}} \, dr$, and the travel time is
$T(p) = 2 \int_{r_p}^{R} \frac{\eta(r)^2}{r \sqrt{\eta(r)^2 - p^2}} \, dr$; the same definitions,
with $r/w(r)$ in place of $\eta$, apply to another speed profile $w$. For every ray parameter
$p \in (\eta(r_0), \eta(R))$:
0. the turning radius $r_p \in (r_0, R)$ satisfies $\eta(r_p) = p$;
1. (Benndorf) $\tau(p) = T(p) - p \Delta(p)$ has derivative $-\Delta(p)$, hence
   $dT/dp = p \, d\Delta/dp$ wherever $\Delta$ is differentiable;
2. $\ln(R/r_{p_1}) = \frac{1}{\pi} \int_{p_1}^{\eta(R)} \frac{\Delta(p)}{\sqrt{p^2 - p_1^2}} \, dp$
   and $v(r_{p_1}) = r_{p_1}/p_1$ for every $p_1 \in (\eta(r_0), \eta(R))$;
3. if moreover $\Delta$ is strictly decreasing and $C^1$ on $(\eta(r_0), \eta(R))$
   with $\Delta(p) \to 0$ as $p \to \eta(R)^-$, and $P$ inverts $\Delta$ there
   ($P(\Delta(p)) = p$), then for every $p_1 \in (\eta(r_0), \eta(R))$,
   $\ln(R/r_{p_1}) = \frac{1}{\pi} \int_0^{\Delta(p_1)} \cosh^{-1}(P(\Delta)/p_1) \, d\Delta$, where
   $\cosh^{-1} x = \ln(x + \sqrt{x^2 - 1})$;
4. consequently, if a second speed profile $w$ satisfies the same hypotheses ($w > 0$ on
   $[r_0, R]$, and $r/w(r)$ of class $C^1$ with positive derivative on $[r_0, R]$), the epicentral
   distances of both profiles are strictly decreasing on their ray-parameter intervals
   $(\eta(r_0), \eta(R))$ and $(r_0/w(r_0), R/w(R))$, and the two travel-time curves
   $\{(\Delta(p), T(p))\}$ over those intervals are the same set, then $w = v$ on $[r_0, R]$.

Sources:
- G. Herglotz, Über das Benndorfsche Problem der Fortpflanzungsgeschwindigkeit der Erdbebenstrahlen,
  *Physikalische Zeitschrift* 8 (1907), pp. 145–147, credited for items 2 and 3, as presented in
  K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed., University Science Books (2002),
  §9.4.1 and Box 9.3, pp. 414–423 (not read; unverified).
- E. Wiechert and K. Zoeppritz, Über Erdbebenwellen, *Nachrichten von der Königlichen Gesellschaft
  der Wissenschaften zu Göttingen, Mathematisch-Physikalische Klasse* (1907), pp. 415–549, credited
  for items 2 and 3, as presented in K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed.,
  University Science Books (2002), §9.4.1 and Box 9.3, pp. 414–423 (not read; unverified).
- K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed., University Science Books (2002),
  §9.3, pp. 407–413, for item 1, and §9.4.1 with Box 9.3, pp. 414–423, for items 2 and 3
  (not read; unverified). -/
public theorem herglotz_wiechert_seismic_abel_inversion
    (R r₀ : ℝ) (v : ℝ → ℝ) (hr₀ : 0 < r₀) (hR : r₀ < R)
    (hv : ∀ r ∈ Icc r₀ R, 0 < v r)
    (hη : ContDiffOn ℝ 1 (fun r => r / v r) (Icc r₀ R))
    (hη' : ∀ r ∈ Icc r₀ R, 0 < derivWithin (fun r => r / v r) (Icc r₀ R) r) :
    let η : ℝ → ℝ := fun r => r / v r
    let Δ : ℝ → ℝ := epicentralDistance η r₀ R
    let T : ℝ → ℝ := travelTime η r₀ R
    (∀ p ∈ Ioo (η r₀) (η R),
      turningRadius η r₀ R p ∈ Ioo r₀ R ∧ η (turningRadius η r₀ R p) = p) ∧
    (∀ p ∈ Ioo (η r₀) (η R),
      HasDerivAt (fun q => T q - q * Δ q) (-Δ p) p ∧
      (DifferentiableAt ℝ Δ p → HasDerivAt T (p * deriv Δ p) p)) ∧
    (∀ p₁ ∈ Ioo (η r₀) (η R),
      Real.log (R / turningRadius η r₀ R p₁) =
        (1 / Real.pi) * ∫ p in p₁..η R, Δ p / Real.sqrt (p ^ 2 - p₁ ^ 2) ∧
      v (turningRadius η r₀ R p₁) = turningRadius η r₀ R p₁ / p₁) ∧
    (StrictAntiOn Δ (Ioo (η r₀) (η R)) → ContDiffOn ℝ 1 Δ (Ioo (η r₀) (η R)) →
      Tendsto Δ (nhdsWithin (η R) (Iio (η R))) (nhds 0) →
      ∀ P : ℝ → ℝ, (∀ p ∈ Ioo (η r₀) (η R), P (Δ p) = p) →
      ∀ p₁ ∈ Ioo (η r₀) (η R),
        Real.log (R / turningRadius η r₀ R p₁) =
          (1 / Real.pi) * ∫ d in (0 : ℝ)..Δ p₁, arcosh (P d / p₁)) ∧
    (∀ w : ℝ → ℝ, (∀ r ∈ Icc r₀ R, 0 < w r) →
      ContDiffOn ℝ 1 (fun r => r / w r) (Icc r₀ R) →
      (∀ r ∈ Icc r₀ R, 0 < derivWithin (fun r => r / w r) (Icc r₀ R) r) →
      StrictAntiOn Δ (Ioo (η r₀) (η R)) →
      StrictAntiOn (epicentralDistance (fun r => r / w r) r₀ R)
        (Ioo (r₀ / w r₀) (R / w R)) →
      ((fun p => (Δ p, T p)) '' Ioo (η r₀) (η R) =
        (fun p => (epicentralDistance (fun r => r / w r) r₀ R p,
          travelTime (fun r => r / w r) r₀ R p)) '' Ioo (r₀ / w r₀) (R / w R)) →
      ∀ r ∈ Icc r₀ R, w r = v r) := by
  let η : ℝ → ℝ := fun r => r / v r
  have H : Profile η r₀ R := ⟨hr₀, hR, fun r hr => div_pos (hr₀.trans_le hr.1) (hv r hr),
    hη, hη'⟩
  refine ⟨fun _ hp => H.turn hp, ?_, ?_, ?_, ?_⟩
  · intro p hp
    refine ⟨H.benndorf hp, fun hd => ?_⟩
    have h := (H.benndorf hp).add ((hasDerivAt_id' p).mul hd.hasDerivAt)
    convert h using 1
    · ext q
      simp [η]
    · ring
  · intro p hp
    refine ⟨H.inversion hp, ?_⟩
    have he := (H.turn hp).2
    have ht := hr₀.trans (H.turn hp).1.1
    change v (turningRadius η r₀ R p) = turningRadius η r₀ R p / p
    conv_rhs => arg 2; rw [← he]
    exact (div_div_cancel₀ ht.ne').symm
  · intro ha hc hl P hP p hp
    have hz : epicentralDistance η r₀ R (η R) = 0 := by
      rw [epicentralDistance, H.turn_eq (right_mem_Icc.mpr hR.le)]
      simp
    rw [H.inversion hp, change_distance hp (H.ray_pos hp) ha hc hz hl P hP]
  · intro w hw hwc hwd ha hb hs r hr
    have G : Profile (fun s => s / w s) r₀ R :=
      ⟨hr₀, hR, fun s h => div_pos (hr₀.trans_le h.1) (hw s h), hwc, hwd⟩
    have he : r / v r = r / w r := H.unique G ha hb hs hr
    have hr' := (hr₀.trans_le hr.1).ne'
    simpa only [div_div_cancel₀ hr'] using congrArg (fun x => r / x) he.symm

end

end WantedExt.EarthScience.SeismicElectromagneticInverseTheoryWanted
