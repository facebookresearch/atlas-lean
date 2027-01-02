/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A quasiconformal image of uncountably many lines with no rectifiable curve

`qcMapUnrectifiableImagesOfUncountablyManyLines_holds` proves the
Bishop–Hakobyan–Williams theorem. There is a quasiconformal homeomorphism of the plane
and an uncountable set of vertical lines whose combined image contains no nonconstant
rectifiable curve.

We deform the plane on successively thinner vertical strips. Each strip gives rise to two
smaller strips on which the deformation is close to an expanding similarity. The distortion
of circles stays uniformly bounded, while the expansion on the selected lines tends to
infinity at small scales. Subdividing a curve in the image shows that finite variation
forces its preimage to be constant.

## References

* AimPL, Mapping theory in metric spaces, Problem 5.3 (H. Hakobyan, L. Kovalev and J. Tyson).
* C. J. Bishop, H. Hakobyan and M. Williams, Quasisymmetric dimension distortion of Ahlfors
  regular subsets of a metric space, Geom. Funct. Anal. 26 (2016), 379–421, Corollary 1.8.


## Attribution
Source: AimPL: Mapping theory in metric spaces, Problem 5.3 (H. Hakobyan, L. Kovalev, J. Tyson),
http://aimpl.org/mappingmetric/5/. UnsolvedMath record UM-20000592 (`AIM-ANALYSIS-0124`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Analysis.QuasiconformalUnrectifiableLinesAIMAnalysisProblem124Wanted

open Metric

/-- A homeomorphism `f` of `ℂ` is quasiconformal (metric definition): there is `H` such that at
every `z`, for all small `r > 0`,
`max_{|w - z| = r} |f w - f z| ≤ H · min_{|w - z| = r} |f w - f z|`
(equivalently `limsup_{r → 0} max / min` is bounded uniformly in `z`). -/
def IsQuasiconformal (f : ℂ ≃ₜ ℂ) : Prop :=
  ∃ H : ℝ, ∀ z : ℂ, ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0),
    sSup ((fun w => ‖f w - f z‖) '' sphere z r) ≤
      H * sInf ((fun w => ‖f w - f z‖) '' sphere z r)

/-- `S ⊆ ℂ` contains a nonconstant rectifiable curve: a continuous `γ : [0, 1] → S` of finite
length (bounded total variation, `BoundedVariationOn`) that is not constant. -/
def ContainsRectifiableCurve (S : Set ℂ) : Prop :=
  ∃ γ : ℝ → ℂ, ContinuousOn γ (Set.Icc 0 1) ∧ BoundedVariationOn γ (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ S) ∧ ∃ t ∈ Set.Icc (0 : ℝ) 1, γ t ≠ γ 0

/-- The question of Hakobyan, Kovalev and Tyson (AimPL, Mapping theory in metric spaces, Problem
5.3): some quasiconformal map `f` of the plane and some uncountable `E ⊆ ℝ` are such that the image
`f(E × ℝ)` of the union of the vertical lines through the points of `E` contains no nonconstant
rectifiable curve. -/
def qcMapUnrectifiableImagesOfUncountablyManyLines : Prop :=
  ∃ f : ℂ ≃ₜ ℂ, IsQuasiconformal f ∧ ∃ E : Set ℝ, ¬ E.Countable ∧
    ¬ ContainsRectifiableCurve (f '' {z : ℂ | z.re ∈ E})

open Filter Topology Set

noncomputable section

open Complex (I)

-- On the central line the vertical derivative of the displacement is I times
-- its horizontal derivative. The second harmonic keeps the speed of the deformed
-- line above one even where the first harmonic has zero derivative.
private def wave (t : ℝ) : ℂ :=
  (Real.sin t : ℂ) * (1 / 100) - (Real.sin (2 * t) : ℂ) * (I / 100000)

private def tilt (t : ℝ) : ℂ :=
  (Real.cos t : ℂ) * (-I / 100) - (Real.cos (2 * t) : ℂ) * (1 / 50000)

private lemma wave_deriv (t : ℝ) : HasDerivAt wave (I * tilt t) t := by
  have h := ((Real.hasDerivAt_sin t).ofReal_comp.mul_const (1 / 100 : ℂ)).sub
    ((((hasDerivAt_id' t).const_mul 2).sin).ofReal_comp.mul_const (I / 100000))
  convert h using 1
  · rfl
  simp [tilt]
  ring_nf
  simp [Complex.I_sq]
  ring

private lemma tilt_deriv (t : ℝ) : ∃ v : ℂ, HasDerivAt tilt v t ∧ ‖v‖ ≤ 1 / 50 := by
  refine ⟨_, ((Real.hasDerivAt_cos t).ofReal_comp.mul_const (-I / 100)).sub
    ((((hasDerivAt_id' t).const_mul 2).cos).ofReal_comp.mul_const (1 / 50000)), ?_⟩
  apply (norm_sub_le ..).trans
  norm_num [norm_mul, norm_div, -Complex.ofReal_sin, -Complex.ofReal_cos]
  linarith [Real.abs_sin_le_one t, Real.abs_sin_le_one (2 * t)]

private lemma wave_norm (t : ℝ) : ‖wave t‖ ≤ 1 / 50 := by
  unfold wave
  apply (norm_sub_le ..).trans
  norm_num [norm_mul, norm_div, -Complex.ofReal_sin, -Complex.ofReal_cos]
  linarith [Real.abs_sin_le_one t, Real.abs_sin_le_one (2 * t)]

private lemma tilt_norm (t : ℝ) : ‖tilt t‖ ≤ 1 / 50 := by
  unfold tilt
  apply (norm_sub_le ..).trans
  norm_num [norm_mul, norm_div, -Complex.ofReal_sin, -Complex.ofReal_cos]
  linarith [Real.abs_cos_le_one t, Real.abs_cos_le_one (2 * t)]

private lemma stretch (t : ℝ) : 1 + 1 / 100000 ≤ ‖1 + tilt t‖ := by
  have h : (1 + 1 / 100000 : ℝ) ^ 2 ≤ ‖1 + tilt t‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [-Complex.ofReal_cos, tilt, Complex.div_re, Complex.div_im, Complex.normSq_apply]
    rw [Real.cos_two_mul]
    nlinarith [sq_nonneg (Real.cos t), sq_nonneg (Real.cos t ^ 2)]
  nlinarith [norm_nonneg (1 + tilt t)]

private lemma tilt_lip (t u : ℝ) : ‖tilt t - tilt u‖ ≤ |t - u| / 50 := by
  choose v hv hb using tilt_deriv
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hv x).hasDerivWithinAt) (fun x _ => hb x) (convex_univ : Convex ℝ (univ : Set ℝ))
    (mem_univ u) (mem_univ t)
  rw [Real.norm_eq_abs] at h
  linarith

private lemma wave_lip (t u : ℝ) : ‖wave t - wave u‖ ≤ |t - u| / 50 := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (wave_deriv x).hasDerivWithinAt)
    (fun x _ => by simpa [norm_mul] using tilt_norm x)
    (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ u) (mem_univ t) (C := 1 / 50)
  rw [Real.norm_eq_abs] at h
  linarith

private lemma wave_approx (t u a r : ℝ) (ht : |t - a| ≤ r) (hu : |u - a| ≤ r) :
    ‖wave t - wave u - I * tilt a * ((t : ℂ) - u)‖ ≤ r / 50 * |t - u| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => ((wave_deriv x).sub (((hasDerivAt_id' x).ofReal_comp).const_mul
      (I * tilt a))).hasDerivWithinAt)
    (C := r / 50) (fun x hx => by
      rw [Complex.ofReal_one, mul_one, ← mul_sub, norm_mul, Complex.norm_I, one_mul]
      exact (tilt_lip x a).trans (div_le_div_of_nonneg_right
        (by simpa [Real.dist_eq] using (mem_closedBall.mp hx)) (by norm_num)))
    (convex_closedBall a r) (mem_closedBall.mpr (by rwa [Real.dist_eq] : dist u a ≤ r))
    (mem_closedBall.mpr (by rwa [Real.dist_eq] : dist t a ≤ r))
  rw [Real.norm_eq_abs] at h
  convert h using 2
  simp only [Pi.sub_apply]
  ring

private lemma re_bound (x y : ℂ) : |x.re - y.re| ≤ dist x y := by
  rw [dist_eq_norm]
  exact Complex.abs_re_le_norm (x - y)

private lemma im_bound (x y : ℂ) : |x.im - y.im| ≤ dist x y := by
  rw [dist_eq_norm]
  exact Complex.abs_im_le_norm (x - y)

private def cut (x : ℝ) : ℝ := max 0 (min 1 (2 - |x|))

private def bump (z : ℂ) : ℂ :=
  (cut z.re : ℂ) * (wave z.im + z.re * tilt z.im)

private lemma cut_lip (x y : ℝ) : |cut x - cut y| ≤ |x - y| := by
  have h := abs_sub_abs_le_abs_sub x y
  have k := abs_sub_abs_le_abs_sub y x
  rw [abs_sub_comm y x] at k
  have := abs_nonneg (x - y)
  unfold cut
  rw [abs_le]
  grind

private lemma bump_zero (z : ℂ) (hz : 2 ≤ |z.re|) : bump z = 0 := by
  have : cut z.re = 0 := max_eq_left ((min_le_right ..).trans (by linarith))
  simp [bump, this]

private lemma core_norm (z : ℂ) (hz : |z.re| ≤ 2) :
    ‖wave z.im + z.re * tilt z.im‖ ≤ 3 / 50 := by
  apply (norm_add_le ..).trans
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  linarith [wave_norm z.im, mul_le_mul hz (tilt_norm z.im) (norm_nonneg _) (by norm_num)]

private lemma cut_norm (x : ℝ) : ‖(cut x : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, cut, abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left ..)

private lemma bump_norm (z : ℂ) : ‖bump z‖ ≤ 1 := by
  rcases le_total 2 |z.re| with h | h
  · simp [bump_zero z h]
  rw [bump, norm_mul]
  exact (mul_le_mul (cut_norm _) (core_norm z h) (norm_nonneg _) zero_le_one).trans
    (by norm_num)

private lemma bump_aux (x y : ℂ) (hx : |x.re| ≤ 2) :
    ‖bump x - bump y‖ ≤ dist x y / 4 := by
  have h := re_bound x y
  have k := im_bound x y
  have h1 : ‖(wave x.im + x.re * tilt x.im) - (wave y.im + y.re * tilt y.im)‖ ≤
      4 / 50 * dist x y := by
    rw [show (wave x.im + x.re * tilt x.im) - (wave y.im + y.re * tilt y.im) =
      wave x.im - wave y.im + (x.re : ℂ) * (tilt x.im - tilt y.im) +
        ((x.re : ℂ) - y.re) * tilt y.im by ring]
    apply (norm_add_le ..).trans
    refine (add_le_add_left (norm_add_le ..) _).trans ?_
    rw [norm_mul, norm_mul, ← Complex.ofReal_sub x.re y.re, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [wave_lip x.im y.im,
      mul_le_mul hx (tilt_lip x.im y.im) (norm_nonneg _) (by norm_num),
      mul_le_mul h (tilt_norm y.im) (norm_nonneg _) dist_nonneg]
  unfold bump
  rw [show ∀ a b c d : ℂ, a * b - c * d = (a - c) * b + c * (b - d) from
    fun a b c d => by ring]
  apply (norm_add_le ..).trans
  rw [norm_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  linarith [mul_le_mul ((cut_lip _ _).trans h) (core_norm x hx) (norm_nonneg _) dist_nonneg,
    mul_le_mul (cut_norm y.re) h1 (norm_nonneg _) zero_le_one, dist_nonneg (x := x) (y := y)]

private lemma bump_lip (x y : ℂ) : ‖bump x - bump y‖ ≤ dist x y / 4 := by
  rcases le_total |x.re| 2 with hx | hx
  · exact bump_aux x y hx
  rcases le_total |y.re| 2 with hy | hy
  · rw [norm_sub_rev, dist_comm]
    exact bump_aux y x hy
  rw [bump_zero x hx, bump_zero y hy, sub_zero, norm_zero]
  positivity

private lemma bump_approx (x y : ℂ) (a r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hx : |x.re| ≤ r) (hy : |y.re| ≤ r) (hx' : |x.im - a| ≤ r) (hy' : |y.im - a| ≤ r) :
    ‖bump x - bump y - tilt a * (x - y)‖ ≤ r * dist x y := by
  have hcut (z : ℂ) (hz : |z.re| ≤ r) : cut z.re = 1 := by
    rw [cut, min_eq_left (by linarith : 1 ≤ 2 - |z.re|), max_eq_right zero_le_one]
  have he : bump x - bump y - tilt a * (x - y) =
      wave x.im - wave y.im - I * tilt a * ((x.im : ℂ) - y.im) +
        (x.re : ℂ) * (tilt x.im - tilt y.im) +
        ((x.re : ℂ) - y.re) * (tilt y.im - tilt a) := by
    rw [bump, bump, hcut x hx, hcut y hy, Complex.ofReal_one,
      show x - y = ((x.re : ℂ) + x.im * I) - ((y.re : ℂ) + y.im * I) by simp]
    ring
  rw [he]
  apply (norm_add_le ..).trans
  refine (add_le_add_left (norm_add_le ..) _).trans ?_
  rw [norm_mul, norm_mul, ← Complex.ofReal_sub x.re y.re, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  linarith [wave_approx _ _ _ _ hx' hy',
    mul_le_mul hx (tilt_lip x.im y.im) (norm_nonneg _) hr,
    mul_le_mul (re_bound x y) ((tilt_lip y.im a).trans
      (div_le_div_of_nonneg_right hy' (by norm_num))) (norm_nonneg _) dist_nonneg,
    mul_le_mul_of_nonneg_left (im_bound x y) hr,
    mul_nonneg hr (dist_nonneg (x := x) (y := y))]

private def coord (c s : ℝ) (z : ℂ) := (z - c) / (s : ℂ)

private def ripple (c s : ℝ) (z : ℂ) := (s : ℂ) * bump (coord c s z)

private lemma coord_sub (c : ℝ) {s : ℝ} (hs : 0 < s) (x y : ℂ) :
    (s : ℂ) * (coord c s x - coord c s y) = x - y := by
  have h : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  unfold coord
  field_simp
  ring

private lemma coord_dist (c : ℝ) {s : ℝ} (hs : 0 < s) (x y : ℂ) :
    s * dist (coord c s x) (coord c s y) = dist x y := by
  simpa only [dist_eq_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] using
    congrArg norm (coord_sub c hs x y)

private lemma ripple_zero {c s : ℝ} (hs : 0 < s) {z : ℂ} (h : 2 * s ≤ |z.re - c|) :
    ripple c s z = 0 := by
  apply mul_eq_zero_of_right
  apply bump_zero
  rwa [coord, Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re, abs_div, abs_of_pos hs,
    le_div_iff₀ hs]

private lemma ripple_lip (c : ℝ) {s : ℝ} (hs : 0 < s) (x y : ℂ) :
    ‖ripple c s x - ripple c s y‖ ≤ dist x y / 4 := by
  rw [ripple, ripple, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
    ← coord_dist c hs x y, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (bump_lip ..) hs.le

private lemma ripple_approx (c : ℝ) {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (hr' : r ≤ 1)
    (z x y : ℂ) (hx : |x.re - c| ≤ r * s) (hy : |y.re - c| ≤ r * s)
    (hx' : dist x z ≤ r * s) (hy' : dist y z ≤ r * s) :
    let q := tilt (coord c s z).im
    ‖ripple c s x - ripple c s y - q * (x - y)‖ ≤ r * dist x y := by
  have ha (w : ℂ) (hw : |w.re - c| ≤ r * s) : |(coord c s w).re| ≤ r := by
    rwa [coord, Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re, abs_div, abs_of_pos hs,
      div_le_iff₀ hs]
  have hb (w : ℂ) (hw : dist w z ≤ r * s) :
      |(coord c s w).im - (coord c s z).im| ≤ r := by
    apply (im_bound ..).trans
    apply le_of_mul_le_mul_left _ hs
    rwa [coord_dist c hs, mul_comm s]
  dsimp only
  rw [ripple, ripple, ← mul_sub, ← coord_sub c hs x y, mul_left_comm _ (s : ℂ),
    ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
    ← coord_dist c hs x y, mul_left_comm r]
  exact mul_le_mul_of_nonneg_left
    (bump_approx _ _ _ _ hr.le hr' (ha x hx) (ha y hy) (hb x hx') (hb y hy')) hs.le

-- Choose a common scale small enough for the supports to be disjoint.
private lemma strips (C : Set ℝ) (hC : C.Finite) {b : ℝ} (hb : 0 < b) :
    ∃ s ∈ Ioo 0 b, ∃ d : ℂ → ℂ,
      (∀ z, ‖d z‖ ≤ s) ∧ (∀ x y, ‖d x - d y‖ ≤ dist x y / 2) ∧
      (∀ z, d z ≠ 0 → ∃ c ∈ C, |z.re - c| ≤ 2 * s) ∧
      ∀ c ∈ C, ∀ z, |z.re - c| ≤ 2 * s → d z = ripple c s z := by
  classical
  have sep : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ c ∈ C, ∀ a ∈ C, c ≠ a → 4 * s < |c - a| := by
    refine hC.eventually_all.mpr fun c _ => hC.eventually_all.mpr fun a _ => ?_
    by_cases h : c = a
    · simp [h]
    filter_upwards [(eventually_lt_nhds (show 0 < |c - a| / 4 by
      exact div_pos (abs_pos.mpr (sub_ne_zero.mpr h)) (by norm_num))).filter_mono
      nhdsWithin_le_nhds] with s hs
    intro _
    linarith
  obtain ⟨s, hs, hsb, hsep⟩ := (eventually_mem_nhdsWithin.and
    (((eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds).and sep)).exists
  change 0 < s at hs
  have aux (z : ℂ) : ∃ v : ℂ, ‖v‖ ≤ s ∧
      (v ≠ 0 → ∃ c ∈ C, |z.re - c| ≤ 2 * s) ∧
      ∀ c ∈ C, |z.re - c| ≤ 2 * s → v = ripple c s z := by
    by_cases h : ∃ c ∈ C, |z.re - c| ≤ 2 * s
    · obtain ⟨c, hc, hz⟩ := h
      refine ⟨ripple c s z, ?_, fun _ => ⟨c, hc, hz⟩, fun a ha hza => ?_⟩
      · rw [ripple, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
        exact mul_le_of_le_one_right hs.le (bump_norm _)
      have : c = a := by
        by_contra hn
        linarith [hsep c hc a ha hn, abs_sub_le c z.re a, abs_sub_comm c z.re]
      rw [this]
    · exact ⟨0, by simpa using hs.le, fun hn => (hn rfl).elim,
        fun c hc hz => (h ⟨c, hc, hz⟩).elim⟩
  choose d hd hne he using aux
  refine ⟨s, ⟨hs, hsb⟩, d, hd, ?_, hne, fun c hc z => he z c hc⟩
  intro x y
  by_cases h : ∃ c ∈ C, |x.re - c| ≤ 2 * s ∧ |y.re - c| ≤ 2 * s
  · obtain ⟨c, hc, hx, hy⟩ := h
    rw [he x c hc hx, he y c hc hy]
    linarith [ripple_lip c hs x y, dist_nonneg (x := x) (y := y)]
  have small (u v : ℂ) (huv : ¬ ∃ c ∈ C, |u.re - c| ≤ 2 * s ∧ |v.re - c| ≤ 2 * s) :
      ‖d u‖ ≤ dist u v / 4 := by
    by_cases hu : d u = 0
    · rw [hu, norm_zero]
      positivity
    obtain ⟨c, hc, hu'⟩ := hne u hu
    have hv : 2 * s ≤ |v.re - c| := le_of_not_ge fun hv => huv ⟨c, hc, hu', hv⟩
    simpa only [he u c hc hu', ripple_zero hs hv, sub_zero] using ripple_lip c hs u v
  have hy := small y x (fun ⟨c, hc, hy, hx⟩ => h ⟨c, hc, hx, hy⟩)
  rw [dist_comm] at hy
  linarith [norm_sub_le (d x) (d y), small x y h]

private lemma near_id (d : ℂ → ℂ) (hd : ∀ x y, ‖d x - d y‖ ≤ dist x y / 2) :
    Function.Surjective (fun x => x + d x) ∧ UniformContinuous (fun x => x + d x) ∧
    ∀ x y, dist x y / 2 ≤ dist (x + d x) (y + d y) ∧
      dist (x + d x) (y + d y) ≤ 2 * dist x y := by
  have h (x y : ℂ) : dist x y / 2 ≤ dist (x + d x) (y + d y) ∧
      dist (x + d x) (y + d y) ≤ 2 * dist x y := by
    have hx := hd x y
    rw [dist_eq_norm] at hx
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_comm]
    constructor
    · linarith [norm_sub_le (x - y + (d x - d y)) (d x - d y),
        show ‖x - y + (d x - d y) - (d x - d y)‖ = ‖x - y‖ by simp]
    · linarith [norm_add_le (x - y) (d x - d y), norm_nonneg (x - y)]
  refine ⟨fun y => ?_, LipschitzWith.uniformContinuous (K := 2)
    (lipschitzWith_iff_dist_le_mul.mpr fun x y => by simpa using (h x y).2), h⟩
  have hc : ContractingWith (1 / 2) (fun x => y - d x) := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun x z => ?_⟩
    rw [dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev]
    push_cast
    linarith [hd x z]
  exact ⟨_, eq_sub_iff_add_eq.mp hc.fixedPoint_isFixedPt.symm⟩

private def growth : ℝ := 1 + 1 / 200000

private lemma growth_gt : 1 < growth := by norm_num [growth]

private def Near (C : Set ℝ) (t R : ℝ) := ∃ c ∈ C, |t - c| ≤ R

-- If the center of a ball of radius 4R lies within 4R of a selected line, the map
-- expands distances in that ball by factors between L and H * L. The local scale L
-- can vary from ball to ball, but B bounds it below and H stays below two.
private structure Stage where
  f : ℂ → ℂ
  uc : UniformContinuous f
  onto : Function.Surjective f
  C : Set ℝ
  fin : C.Finite
  R : ℝ
  pos : 0 < R
  B : ℝ
  big : 1 ≤ B
  H : ℝ
  hlo : 1 ≤ H
  hhi : H < 2
  control : ∀ z : ℂ, Near C z.re (4 * R) → ∃ L ≥ B, ∀ x y : ℂ,
    dist x z ≤ 4 * R → dist y z ≤ 4 * R →
    L * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ H * L * dist x y

private structure Step (p q : Stage) : Prop where
  grow : q.B = p.B * growth
  shrink : q.R ≤ p.R / 16
  split : q.C = p.C ∪ (fun c => c + q.R) '' p.C
  close : ∀ x, dist (q.f x) (p.f x) ≤ p.R / 100
  fixed : ∀ x, ¬ Near p.C x.re (p.R / 2) → q.f x = p.f x
  bounds : ∀ z : ℂ, Near p.C z.re (2 * p.R) → ∃ L ≥ p.B, ∀ x : ℂ,
    dist x z ≤ p.R → L * dist x z / 2 ≤ dist (q.f x) (q.f z) ∧
      dist (q.f x) (q.f z) ≤ 4 * L * dist x z

private lemma tilt_bounds {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 200000)
    (a : ℝ) (x y u v : ℂ)
    (h : ‖u - v - tilt a * (x - y)‖ ≤ r * dist x y) :
    let K := ‖1 + tilt a‖ - r
    growth ≤ K ∧ K * dist x y ≤ dist (x + u) (y + v) ∧
      dist (x + u) (y + v) ≤ (1 + 2 * r) * K * dist x y := by
  have he : |dist (x + u) (y + v) - ‖1 + tilt a‖ * dist x y| ≤ r * dist x y := by
    rw [dist_eq_norm, dist_eq_norm x y, ← norm_mul]
    apply (abs_norm_sub_norm_le ..).trans
    rw [show x + u - (y + v) - (1 + tilt a) * (x - y) = u - v - tilt a * (x - y) by ring]
    rwa [dist_eq_norm] at h
  have hk : growth ≤ ‖1 + tilt a‖ - r := by unfold growth; linarith [stretch a]
  refine ⟨hk, by linarith [(abs_le.mp he).1], ?_⟩
  have hh := mul_le_mul_of_nonneg_right (growth_gt.le.trans hk)
    (mul_nonneg hr.le (dist_nonneg (x := x) (y := y)))
  linarith [(abs_le.mp he).2]

private lemma near_mono {C : Set ℝ} {t R S : ℝ} (h : Near C t R) (hle : R ≤ S) :
    Near C t S := by
  obtain ⟨c, hc, ht⟩ := h
  exact ⟨c, hc, ht.trans hle⟩

private lemma near_split {C : Set ℝ} {t R S : ℝ} (hR : 0 < R)
    (h : Near (C ∪ (fun c => c + R) '' C) t S) : Near C t (S + R) := by
  obtain ⟨c, hc | ⟨a, ha, rfl⟩, ht⟩ := h
  · exact ⟨c, hc, by linarith⟩
  exact ⟨a, ha, by rw [abs_le]; constructor <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]⟩

-- Precompose with a perturbation supported near the old lines. Choose the next
-- radius using the remaining margin in the distortion bound H < 2.
private lemma advance (p : Stage) : ∃ q, Step p q := by
  have hp := p.pos
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.mp p.uc (p.R / 100) (by positivity)
  obtain ⟨s, ⟨hs, hs'⟩, d, hd, hlip, hsupp, he⟩ :=
    strips p.C p.fin (lt_min hδ (show 0 < p.R / 8 by positivity))
  obtain ⟨hsδ, hsp⟩ := lt_min_iff.mp hs'
  obtain ⟨ho, hc, hdist⟩ := near_id d hlip
  have hd' (x : ℂ) : dist (x + d x) x ≤ s := by simpa [dist_eq_norm] using hd x
  have hd'' (z x : ℂ) (hx : dist x z ≤ p.R) : dist (x + d x) z ≤ 4 * p.R := by
    linarith [dist_triangle (x + d x) x z, hd' x]
  let r := min (1 / 200000) ((2 - p.H) / 8)
  have hr : 0 < r := lt_min (by norm_num) (by linarith [p.hhi])
  have hr' : r ≤ 1 / 200000 := min_le_left ..
  have hr1 : r ≤ 1 := by linarith
  let R := r * s / 16
  have hR : 0 < R := by unfold R; positivity
  have hsmall : R ≤ p.R / 16 := by
    unfold R
    linarith [mul_le_of_le_one_left hs.le hr1]
  have hH : p.H * (1 + 2 * r) < 2 := by
    have hr'' : r ≤ (2 - p.H) / 8 := min_le_right ..
    linarith [mul_lt_mul_of_pos_right p.hhi hr]
  let q : Stage := {
    f := p.f ∘ fun x => x + d x
    uc := p.uc.comp hc
    onto := p.onto.comp ho
    C := p.C ∪ (fun c => c + R) '' p.C
    fin := p.fin.union (p.fin.image _)
    R := R
    pos := hR
    B := p.B * growth
    big := one_le_mul_of_one_le_of_one_le p.big growth_gt.le
    H := p.H * (1 + 2 * r)
    hlo := one_le_mul_of_one_le_of_one_le p.hlo (by linarith)
    hhi := hH
    control := by
      intro z hz
      obtain ⟨c, hcp, hcz⟩ := near_split hR hz
      obtain ⟨L, hL, hctrl⟩ := p.control z ⟨c, hcp, by linarith⟩
      have hL0 := zero_le_one.trans (p.big.trans hL)
      let a := (coord c s z).im
      let K := ‖1 + tilt a‖ - r
      have hK : growth ≤ K := by unfold K growth; linarith [stretch a]
      refine ⟨L * K, mul_le_mul hL hK (zero_le_one.trans growth_gt.le) hL0, ?_⟩
      intro x y hx hy
      have hnear (w : ℂ) (hw : dist w z ≤ 4 * R) : |w.re - c| ≤ r * s := by
        linarith [abs_sub_le w.re z.re c, re_bound w z, show r * s = 16 * R by unfold R; ring]
      have he' (w : ℂ) (hw : dist w z ≤ 4 * R) : d w = ripple c s w :=
        he c hcp w ((hnear w hw).trans (mul_le_mul_of_nonneg_right (by linarith) hs.le))
      have ht := ripple_approx c hs hr hr1 z x y (hnear x hx) (hnear y hy)
        (by unfold R at hx; linarith [mul_pos hr hs])
        (by unfold R at hy; linarith [mul_pos hr hs])
      rw [← he' x hx, ← he' y hy] at ht
      obtain ⟨_, hlo, hhi⟩ := tilt_bounds hr hr' a x y (d x) (d y) ht
      obtain ⟨hl, hh⟩ := hctrl _ _ (hd'' z x (by linarith)) (hd'' z y (by linarith))
      change K * _ ≤ _ at hlo
      change _ ≤ _ * K * _ at hhi
      constructor
      · rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left hlo hL0).trans hl
      · apply hh.trans
        apply (mul_le_mul_of_nonneg_left hhi
          (mul_nonneg (zero_le_one.trans p.hlo) hL0)).trans
        exact le_of_eq (by ring) }
  refine ⟨q, rfl, hsmall, rfl, fun x => (hu ((hd' x).trans_lt hsδ)).le, ?_, ?_⟩
  · intro x hx
    have h : d x = 0 := by
      by_contra hn
      exact hx (near_mono (hsupp x hn) (by linarith))
    change p.f (x + d x) = p.f x
    rw [h, add_zero]
  intro z hz
  obtain ⟨L, hL, hctrl⟩ := p.control z (near_mono hz (by linarith))
  have hL0 := zero_le_one.trans (p.big.trans hL)
  refine ⟨L, hL, fun x hx => ?_⟩
  obtain ⟨hl, hh⟩ := hctrl _ _ (hd'' z x hx) (hd'' z z (by simpa using hp.le))
  constructor
  · rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (hdist x z).1 hL0).trans hl
  · apply hh.trans
    apply (mul_le_mul_of_nonneg_left (hdist x z).2
      (mul_nonneg (zero_le_one.trans p.hlo) hL0)).trans
    linarith [mul_le_mul_of_nonneg_right p.hhi.le
      (mul_nonneg hL0 (dist_nonneg (x := x) (y := z)))]

private def initial : Stage where
  f := id
  uc := uniformContinuous_id
  onto := Function.surjective_id
  C := {0}
  fin := finite_singleton _
  R := 1
  pos := zero_lt_one
  B := 1
  big := le_rfl
  H := 1
  hlo := le_rfl
  hhi := by norm_num
  control := fun _ _ => ⟨1, le_rfl, fun _ _ _ _ => by simp⟩

private def stage : ℕ → Stage
  | 0 => initial
  | n + 1 => (advance (stage n)).choose

private lemma step (n : ℕ) : Step (stage n) (stage (n + 1)) :=
  (advance (stage n)).choose_spec

private lemma radius_small {ε : ℝ} (hε : 0 < ε) :
    ∃ n, (stage n).R < ε := by
  have bound (n : ℕ) : (stage n).R ≤ (1 / 16 : ℝ) ^ n := by
    induction n with
    | zero => rw [pow_zero]; exact le_rfl
    | succ n ih => rw [pow_succ]; linarith [(step n).shrink]
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 16 : ℝ) < 1)
  exact ⟨n, (bound n).trans_lt hn⟩

private lemma radius_anti : Antitone (fun n => (stage n).R) :=
  antitone_nat_of_succ_le fun n => by
    change (stage (n + 1)).R ≤ (stage n).R
    linarith [(step n).shrink, (stage n).pos]

private lemma converge {X : Type} [MetricSpace X] [CompleteSpace X]
    (u : ℕ → X) {k : ℝ} (hk : 0 < k)
    (h : ∀ n, dist (u (n + 1)) (u n) ≤ k * ((stage n).R - (stage (n + 1)).R)) :
    ∃ x, Tendsto u atTop (𝓝 x) ∧ ∀ n, dist x (u n) ≤ k * (stage n).R := by
  have ht (n m : ℕ) (hm : n ≤ m) : dist (u m) (u n) ≤ k * (stage n).R := by
    suffices dist (u m) (u n) ≤ k * ((stage n).R - (stage m).R) by
      linarith [mul_pos hk (stage m).pos]
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m _ ih => linarith [h m, dist_triangle (u (m + 1)) (u m) (u n)]
  have hc : CauchySeq u := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    obtain ⟨n, hn⟩ := radius_small (div_pos hε hk)
    exact ⟨n, fun m hm => (ht n m hm).trans_lt ((lt_div_iff₀' hk).mp hn)⟩
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨x, hx, fun n => le_of_tendsto (hx.dist tendsto_const_nhds)
    (eventually_atTop.2 ⟨n, ht n⟩)⟩

private def lines : Set ℝ := {x | ∀ n, Near (stage n).C x (stage n).R}

-- At each split choose a center far enough from the next listed real that
-- even the whole tail of the sequence cannot reach it.
private lemma avoid (a : ℕ → ℝ) : ∃ x ∈ lines, x ∉ range a := by
  let u : ℕ → ℝ := Nat.rec 0 fun n t =>
    if |t - a n| < (stage (n + 1)).R / 2 then t + (stage (n + 1)).R else t
  have hu (n : ℕ) : u (n + 1) = u n ∨ u (n + 1) = u n + (stage (n + 1)).R := by
    have he : u (n + 1) = if |u n - a n| < (stage (n + 1)).R / 2 then
        u n + (stage (n + 1)).R else u n := rfl
    rw [he]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hm (n : ℕ) : u n ∈ (stage n).C := by
    induction n with
    | zero => exact mem_singleton _
    | succ n ih =>
      rw [(step n).split]
      rcases hu n with h | h
      · exact Or.inl (h.symm ▸ ih)
      · exact Or.inr ⟨u n, ih, h.symm⟩
  have hd (n : ℕ) : dist (u (n + 1)) (u n) ≤
      1 / 8 * ((stage n).R - (stage (n + 1)).R) := by
    have hs := (step n).shrink
    have hp := (stage n).pos
    rcases hu n with h | h
    · rw [h, dist_self]
      linarith
    rw [Real.dist_eq, h, add_sub_cancel_left, abs_of_pos (stage _).pos]
    linarith
  obtain ⟨x, _, hx⟩ := converge u (by norm_num : (0 : ℝ) < 1 / 8) hd
  refine ⟨x, fun n => ⟨u n, hm n, ?_⟩, ?_⟩
  · rw [← Real.dist_eq]
    linarith [hx n, (stage n).pos]
  rintro ⟨n, rfl⟩
  have ht := hx (n + 1)
  rw [Real.dist_eq, abs_sub_comm] at ht
  have hp := (stage (n + 1)).pos
  change |(if |u n - a n| < (stage (n + 1)).R / 2 then
    u n + (stage (n + 1)).R else u n) - a n| ≤ _ at ht
  split at ht
  · rename_i h
    linarith [(abs_lt.mp h).1, (abs_le.mp ht).2]
  · linarith

private lemma lines_uncountable : ¬ lines.Countable := by
  obtain ⟨x, hx, _⟩ := avoid (fun _ => 0)
  intro hc
  obtain ⟨a, ha⟩ := hc.exists_eq_range ⟨x, hx⟩
  obtain ⟨y, hy, hn⟩ := avoid a
  exact hn (ha ▸ hy)

private lemma limit_exists (x : ℂ) : ∃ y,
    Tendsto (fun n => (stage n).f x) atTop (𝓝 y) ∧
      ∀ n, dist y ((stage n).f x) ≤ 1 / 50 * (stage n).R := by
  refine converge _ (by norm_num) fun n => ?_
  linarith [(step n).close x, (step n).shrink, (stage n).pos]

private def limitMap (x : ℂ) := (limit_exists x).choose

private lemma tail (x : ℂ) (n : ℕ) :
    dist (limitMap x) ((stage n).f x) ≤ 1 / 50 * (stage n).R :=
  (limit_exists x).choose_spec.2 n

private lemma limit_uc : UniformContinuous limitMap := by
  refine Metric.uniformContinuous_iff.mpr fun ε hε => ?_
  obtain ⟨n, hn⟩ := radius_small hε
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp (stage n).uc (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun x y hxy => ?_⟩
  linarith [h hxy, tail x n, tail y n,
    dist_triangle4_right (limitMap x) (limitMap y) ((stage n).f x) ((stage n).f y)]

private def Active (z : ℂ) (r : ℝ) (n : ℕ) :=
  Near (stage n).C z.re (2 * (stage n).R) ∧ r ≤ (stage n).R

-- For an inactive stage, either the ball misses all further perturbations
-- or the uniform error bound is already small relative to the radius.
private lemma inactive {z : ℂ} {r : ℝ} {n : ℕ} (hn : ¬ Active z r n)
    (x : ℂ) (hx : dist x z ≤ r) : dist (limitMap x) ((stage n).f x) ≤ r / 50 := by
  by_cases h : r ≤ (stage n).R
  · have hfar : ¬ Near (stage n).C x.re ((stage n).R / 2) := by
      rintro ⟨c, hc, hxc⟩
      apply hn
      refine ⟨⟨c, hc, ?_⟩, h⟩
      linarith [abs_sub_le z.re x.re c, re_bound z x, dist_comm z x, (stage n).pos]
    have he (m : ℕ) (hm : n ≤ m) :
        ¬ Near (stage m).C x.re ((stage m).R / 2) ∧ (stage m).f x = (stage n).f x := by
      induction m, hm using Nat.le_induction with
      | base => exact ⟨hfar, rfl⟩
      | succ m _ ih =>
        refine ⟨fun hnear => ih.1 ?_, ((step m).fixed x ih.1).trans ih.2⟩
        rw [(step m).split] at hnear
        exact near_mono (near_split (stage _).pos hnear)
          (by linarith [(step m).shrink, (stage m).pos])
    have heq : limitMap x = (stage n).f x :=
      tendsto_nhds_unique (limit_exists x).choose_spec.1
        (tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n, fun m hm => (he m hm).2.symm⟩))
    rw [heq, dist_self]
    exact div_nonneg (dist_nonneg.trans hx) (by norm_num)
  linarith [tail x n]

private lemma last_active {z : ℂ} {r : ℝ} (hr : 0 < r) {n : ℕ} (h : Active z r n) :
    ∃ m ≥ n, Active z r m ∧ ¬ Active z r (m + 1) := by
  classical
  obtain ⟨k, hk⟩ := radius_small hr
  have ex : ∃ m, n ≤ m ∧ ¬ Active z r m := by
    refine ⟨max n k, le_max_left .., fun ha => ?_⟩
    exact hk.not_ge (ha.2.trans (radius_anti (le_max_right ..)))
  have hs := Nat.find_spec ex
  have hlt : n < Nat.find ex := lt_of_le_of_ne hs.1 (fun he => hs.2 (he ▸ h))
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_le n |>.trans_lt hlt))
  have hnm : n ≤ m := by omega
  refine ⟨m, hnm, ?_, by simpa only [hm] using hs.2⟩
  by_contra hn
  exact Nat.find_min ex (show m < Nat.find ex by omega) ⟨hnm, hn⟩

private lemma transfer (z : ℂ) {r L : ℝ} (hr : 0 < r) (hL : 1 ≤ L) {n : ℕ}
    (hn : ¬ Active z r n)
    (h : ∀ x, dist x z = r → L * r / 2 ≤ dist ((stage n).f x) ((stage n).f z) ∧
      dist ((stage n).f x) ((stage n).f z) ≤ 4 * L * r) :
    ∀ x, dist x z = r → L * r / 4 ≤ dist (limitMap x) (limitMap z) ∧
      dist (limitMap x) (limitMap z) ≤ 5 * L * r := by
  intro x hx
  have h₁ := inactive hn x hx.le
  have h₂ := inactive hn z (by simpa using hr.le)
  obtain ⟨h₃, h₄⟩ := h x hx
  have h₅ := mul_le_mul_of_nonneg_right hL hr.le
  constructor
  · linarith [dist_triangle4_left (limitMap x) (limitMap z) ((stage n).f x) ((stage n).f z)]
  · linarith [dist_triangle4_right (limitMap x) (limitMap z) ((stage n).f x) ((stage n).f z)]

private lemma scale_bound (n : ℕ) : (stage n).B = growth ^ n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [(step n).grow, ih, pow_succ]

private lemma active_estimate (z : ℂ) {r : ℝ} (hr : 0 < r) {n : ℕ} (ha : Active z r n) :
    ∃ L ≥ (stage n).B, ∀ x, dist x z = r →
      L * r / 4 ≤ dist (limitMap x) (limitMap z) ∧
        dist (limitMap x) (limitMap z) ≤ 5 * L * r := by
  obtain ⟨m, hm, h, hn⟩ := last_active hr ha
  obtain ⟨L, hL, hb⟩ := (step m).bounds z h.1
  refine ⟨L, ?_, transfer z hr ((stage m).big.trans hL) hn fun x hx => ?_⟩
  · apply le_trans _ hL
    rw [scale_bound, scale_bound]
    exact pow_le_pow_right₀ growth_gt.le hm
  · rw [← hx]
    exact hb x (hx.le.trans h.2)

private lemma estimate (z : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ L ≥ (1 : ℝ), ∀ x, dist x z = r →
      L * r / 4 ≤ dist (limitMap x) (limitMap z) ∧
        dist (limitMap x) (limitMap z) ≤ 5 * L * r := by
  by_cases ha : Active z r 0
  · exact active_estimate z hr ha
  refine ⟨1, le_rfl, transfer z hr le_rfl ha fun x hx => ?_⟩
  change 1 * r / 2 ≤ dist x z ∧ dist x z ≤ 4 * 1 * r
  constructor <;> linarith

private lemma lower : AntilipschitzWith 4 limitMap := by
  refine antilipschitzWith_iff_le_mul_dist.mpr fun x z => ?_
  by_cases h : x = z
  · simp [h]
  obtain ⟨L, hL, he⟩ := estimate z (dist_pos.mpr h)
  push_cast
  linarith [(he x rfl).1, mul_le_mul_of_nonneg_right hL (dist_nonneg (x := x) (y := z))]

private lemma onto : Function.Surjective limitMap := by
  intro y
  change y ∈ range limitMap
  rw [← (lower.isClosed_range limit_uc).closure_eq]
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨n, hn⟩ := radius_small hε
  obtain ⟨x, rfl⟩ := (stage n).onto y
  exact ⟨limitMap x, mem_range_self _, by rw [dist_comm]; linarith [tail x n]⟩

private def mapping : ℂ ≃ₜ ℂ where
  toEquiv := Equiv.ofBijective limitMap ⟨lower.injective, onto⟩
  continuous_toFun := limit_uc.continuous
  continuous_invFun := (lower.to_rightInverse
    (Equiv.ofBijective limitMap ⟨lower.injective, onto⟩).right_inv).continuous

private lemma qc : IsQuasiconformal mapping := by
  refine ⟨20, fun z => ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  obtain ⟨L, _, he⟩ := estimate z hr
  have hn := (NormedSpace.sphere_nonempty (x := z) |>.mpr hr.le).image
    (fun x => ‖mapping x - mapping z‖)
  have hi : L * r / 4 ≤ sInf ((fun x => ‖mapping x - mapping z‖) '' sphere z r) := by
    apply le_csInf hn
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [← dist_eq_norm]
    exact (he x (mem_sphere.mp hx)).1
  apply csSup_le hn
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  rw [← dist_eq_norm]
  exact (he x (mem_sphere.mp hx)).2.trans (by linarith)

private lemma expand (n : ℕ) (x z : ℂ) (hz : z.re ∈ lines)
    (hd : dist x z ≤ (stage n).R) :
    growth ^ n * dist x z ≤ 4 * dist (mapping x) (mapping z) := by
  by_cases he : x = z
  · simp [he]
  have hn : Active z (dist x z) n :=
    ⟨near_mono (hz n) (by linarith [(stage n).pos]), hd⟩
  obtain ⟨L, hL, h⟩ := active_estimate z (dist_pos.mpr he) hn
  rw [← scale_bound]
  change _ ≤ 4 * dist (limitMap x) (limitMap z)
  linarith [(h x rfl).1, mul_le_mul_of_nonneg_right hL (dist_nonneg (x := x) (y := z))]

-- A local lower bound on distances gives a lower bound on variation over the
-- entire interval. Bisect until uniform continuity puts each piece in range.
private lemma curve_bound {γ : ℝ → ℂ} (hc : ContinuousOn γ (Icc 0 1))
    (hv : BoundedVariationOn γ (Icc 0 1))
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ mapping '' {z : ℂ | z.re ∈ lines})
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    growth ^ n * dist (mapping.symm (γ t)) (mapping.symm (γ 0)) ≤
      4 * variationOnFromTo γ (Icc 0 1) 0 t := by
  let u := mapping.symm ∘ γ
  have hu : ContinuousOn u (Icc 0 1) := mapping.symm.continuous.comp_continuousOn hc
  have hm (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) : (u a).re ∈ lines := by
    obtain ⟨z, hz, he⟩ := hs a ha
    unfold u
    rw [Function.comp_apply, ← he, mapping.symm_apply_apply]
    exact hz
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hu) _ (stage n).pos
  have bound (k : ℕ) : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b →
      b - a < 2 ^ k * δ → growth ^ n * dist (u b) (u a) ≤
        4 * variationOnFromTo γ (Icc 0 1) a b := by
    induction k with
    | zero =>
      intro a ha b hb hab hlen
      have hd : dist b a < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab)]
        simpa using hlen
      have he := expand n (u b) (u a) (hm a ha) (hclose b hb a ha hd).le
      rw [show mapping (u b) = γ b from mapping.apply_symm_apply _,
        show mapping (u a) = γ a from mapping.apply_symm_apply _] at he
      rw [variationOnFromTo.eq_of_le _ _ hab]
      apply he.trans
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (hv.mono inter_subset_left).dist_le ⟨hb, hab, le_rfl⟩ ⟨ha, le_rfl, hab⟩
    | succ k ih =>
      intro a ha b hb hab hlen
      rw [pow_succ] at hlen
      let m := (a + b) / 2
      have ham : a ≤ m := by unfold m; linarith
      have hmb : m ≤ b := by unfold m; linarith
      have hmem : m ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans ham, hmb.trans hb.2⟩
      have h₁ := ih a ha m hmem ham (by unfold m; linarith)
      have h₂ := ih m hmem b hb hmb (by unfold m; linarith)
      rw [← variationOnFromTo.add hv.locallyBoundedVariationOn ha hmem hb]
      have hg : 0 ≤ growth ^ n := pow_nonneg (zero_le_one.trans growth_gt.le) _
      linarith only [h₁, h₂, mul_le_mul_of_nonneg_left (dist_triangle (u b) (u m) (u a)) hg]
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (t / δ) (by norm_num : (1 : ℝ) < 2)
  exact bound k 0 (left_mem_Icc.mpr zero_le_one) t ht ht.1
    (by rw [sub_zero]; exact (div_lt_iff₀ hδ).mp hk)

end

/--
**Bishop–Hakobyan–Williams theorem on unrectifiable images of lines.**
There are a quasiconformal homeomorphism $f$ of the plane and an uncountable set
$E \subseteq \mathbb{R}$ such that the image under $f$ of the union of the vertical lines
$\{z : \operatorname{Re} z \in E\}$ contains no nonconstant rectifiable curve.

This theorem proves an affirmative answer to AimPL Problem 5.3 (Mapping theory in metric spaces,
H. Hakobyan, L. Kovalev and J. Tyson, <http://aimpl.org/mappingmetric/5/>): there exist a planar
quasiconformal homeomorphism $f$ and an uncountable set $E \subset \mathbb{R}$ such that the image
$f(E \times \mathbb{R})$ contains no nonconstant rectifiable curves.

Reference: C. J. Bishop, H. Hakobyan and M. Williams, Quasisymmetric dimension distortion of
Ahlfors regular subsets of a metric space, Geom. Funct. Anal. 26 (2016), 379–421, arXiv:1211.0233v3,
Section 1, p. 6, Corollary 1.8 (which establishes the result for an uncountable family of parallel
lines, and in fact for families with Hausdorff dimension arbitrarily close to 1).
-/
public theorem qcMapUnrectifiableImagesOfUncountablyManyLines_holds :
    qcMapUnrectifiableImagesOfUncountablyManyLines := by
  refine ⟨mapping, qc, lines, lines_uncountable, ?_⟩
  rintro ⟨γ, hc, hv, hs, t, ht, hne⟩
  have hd := dist_pos.mpr (mapping.symm.injective.ne hne)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
    (4 * variationOnFromTo γ (Icc 0 1) 0 t / dist (mapping.symm (γ t)) (mapping.symm (γ 0)))
    growth_gt
  exact ((div_lt_iff₀ hd).mp hn).not_ge (curve_bound hc hv hs ht n)

end MathlibExt.Analysis.QuasiconformalUnrectifiableLinesAIMAnalysisProblem124Wanted
