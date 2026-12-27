/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Ulam.Abel
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Perturbation of the two meridian endpoints

The two components track the first and second moments at the cut. Parametrizing the
positive and negative wings by distance from the axis gives two **positive** velocity
factors, but opposite signs in the first moment. The central interval remains spherical.
To apply the smooth integral theorem, continue positive arguments of division and square
root off the region of interest. The continuation cancels from the core difference
outside the support of the perturbation and is inactive elsewhere on a small tube.
-/

@[expose] public noncomputable section

namespace MathlibExt.Geometry.UlamWanted.Ulam

open MathlibExt.Geometry.HippocratesLunesWanted.Geometry.HippocratesLunes (det2)
open MeasureTheory Set Filter Topology
open scoped Real ContDiff

local notation "P" => ℝ × ℝ
local notation "Kernel" => ℝ × ℝ × ℝ × P × P → P
local notation "a" => (1 / 10 : ℝ)
local notation "b" => (1 / 5 : ℝ)

/-- The pair of moments with shifted axial coordinate `y` and squared section radius `d`.
The real square root vanishes for nonpositive arguments. -/
def sectionPair (n : ℕ) (y d : ℝ) : P := (y * √d ^ n, y ^ 2 * √d ^ n)

/-- Smooth coefficients in the cut parameter, zero through `1/5`. For an offset `h(s)`
the intended coefficients are `s h(s)`, `h(s)²`, and `h'(s)` respectively. -/
structure Offset where
  /-- Linear coefficient, before multiplication by twice the axial coordinate. -/
  linear : ℝ → ℝ
  /-- Constant coefficient. -/
  square : ℝ → ℝ
  /-- Shift in the moment coordinate. -/
  shift : ℝ → ℝ
  smooth_linear : ContDiff ℝ ∞ linear
  smooth_square : ContDiff ℝ ∞ square
  smooth_shift : ContDiff ℝ ∞ shift
  zero : ∀ u ≤ b, linear u = 0 ∧ square u = 0 ∧ shift u = 0

namespace Offset

variable (h : Offset) (n : ℕ)

/-- The divided difference factor for amplitude `e`, with `c` applied to the two
denominator parameters. Use `id` for the unmodified factor. -/
def factor (c : ℝ → ℝ) (u v e x : ℝ) : ℝ :=
  x ^ 2 / (c u * c v) - 2 * x * e * meanSlope h.linear (u, v) - e ^ 2 * meanSlope h.square (u, v)

/-- The squared radius left on the spherical core. The denominator is `c u`. -/
def coreGap (c : ℝ → ℝ) (u e x : ℝ) : ℝ :=
  1 - x ^ 2 / c u - 2 * x * e * h.linear u - e ^ 2 * h.square u

/-- The change of the spherical core moments with sign reversed. With `c = id` this is
the forcing from the interval `[-√(1/10), √(1/10)]`. -/
def core (c : ℝ → ℝ) (z : ℝ × ℝ) : P :=
  ∫ x in -√a..√a, sectionPair n x (c (h.coreGap c z.1 0 x)) -
    sectionPair n (x + z.2 * h.shift z.1) (c (h.coreGap c z.1 z.2 x))

/-- The signed moment column at axial coordinate `x` with the vanishing radial factor
removed. The continuation `c` is applied to the denominator parameters and radicand. -/
def column (c : ℝ → ℝ) (u v e x : ℝ) : P :=
  sectionPair n (x + e * h.shift u) (c (h.factor c u v e x))

/-- The contributions of both wings, before taking the difference from the sphere.
`X` and `V` are the displacements and changes in velocity of the two endpoint distances. -/
def wings (c : ℝ → ℝ) (u v e : ℝ) (X V : P) : P :=
  (1 / (2 * √(c v)) + V.1) • h.column n c u v e (√(c v) + X.1) +
    (1 / (2 * √(c v)) + V.2) • h.column n c u v e (-(√(c v) + X.2))

/-- Both wing contributions minus the spherical contributions, with the common factor
`√(u - v) ^ n` removed. -/
def changeKernel (c : ℝ → ℝ) : Kernel := fun z =>
  h.wings n c z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 - h.wings n c z.1 z.2.1 0 0 0

variable {c : ℝ → ℝ}

private lemma smooth_core (hc : ContDiff ℝ ∞ c) (hp : ∀ x, 0 < c x) :
    ContDiff ℝ ∞ (h.core n c) := by
  have hl := h.smooth_linear
  have hq := h.smooth_square
  have hs := h.smooth_shift
  have hd : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × ℝ =>
      sectionPair n z.2 (c (h.coreGap c z.1.1 0 z.2)) -
        sectionPair n (z.2 + z.1.2 * h.shift z.1.1) (c (h.coreGap c z.1.1 z.1.2 z.2))) := by
    unfold sectionPair coreGap
    fun_prop (disch := intro x; exact (hp _).ne')
  exact ContDiff.parametric_intervalIntegral (μ := volume) («a» := -√a) («b» := √a) hd

private lemma smooth_changeKernel (hc : ContDiff ℝ ∞ c) (hp : ∀ x, 0 < c x) :
    ContDiff ℝ ∞ (h.changeKernel n c) := by
  have hl := smooth_meanSlope h.smooth_linear
  have hq := smooth_meanSlope h.smooth_square
  have hs := h.smooth_shift
  let C (z : ℝ × ℝ × ℝ × ℝ) := h.column n c z.1 z.2.1 z.2.2.1 z.2.2.2
  have hC : ContDiff ℝ ∞ C := by
    unfold C column sectionPair factor
    fun_prop (disch := intro x; first | exact (hp _).ne' | exact (mul_pos (hp _) (hp _)).ne')
  let B (v : ℝ) := 1 / (2 * √(c v))
  have hB : ContDiff ℝ ∞ B := by
    unfold B
    fun_prop (disch := intro x; first | exact (hp _).ne' |
      exact (mul_pos (by norm_num : (0 : ℝ) < 2) (Real.sqrt_pos_of_pos (hp _))).ne')
  let W (z : ℝ × ℝ × ℝ × P × P) :=
    (B z.2.1 + z.2.2.2.2.1) • C (z.1, z.2.1, z.2.2.1, √(c z.2.1) + z.2.2.2.1.1) +
    (B z.2.1 + z.2.2.2.2.2) • C (z.1, z.2.1, z.2.2.1, -(√(c z.2.1) + z.2.2.2.1.2))
  have hW : ContDiff ℝ ∞ W := by unfold W; fun_prop (disch := intro x; exact (hp _).ne')
  exact hW.sub (hW.comp (by fun_prop : ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × P × P =>
    (z.1, z.2.1, (0 : ℝ), (0 : P), (0 : P)))))

private lemma regular_changeKernel (hp : ∀ x, 0 < c x) :
    RegularDiagonal a (h.changeKernel n c) := by
  intro u _
  have he (e : ℝ) (X : P) : columns (h.changeKernel n c) u e X =
      (h.column n c u u e (√(c u) + X.1), h.column n c u u e (-(√(c u) + X.2))) := by
    apply Prod.ext <;> simp only [columns, changeKernel, wings, Prod.fst_zero, Prod.snd_zero,
      add_smul, one_smul, zero_smul] <;> abel
  constructor
  · rw [he]
    simp only [det2, column, sectionPair, Prod.fst_zero, Prod.snd_zero, add_zero]
    rw [mul_comm (_ ^ 2 * _) (_ * _)]
    apply moment_det_pos
    · simp [Real.sqrt_pos_of_pos (hp _)]
    · simp [Real.sqrt_pos_of_pos (hp _)]
    · exact pow_pos (Real.sqrt_pos_of_pos (hp _)) _
    · exact pow_pos (Real.sqrt_pos_of_pos (hp _)) _
  · intro e X V
    rw [he]
    simp only [changeKernel, wings, Prod.fst_zero, Prod.snd_zero, add_zero, add_smul]
    abel

private lemma core_zero_parameter (u : ℝ) : h.core n c (u, 0) = 0 := by
  simp [core]

private lemma core_zero_left {u : ℝ} (hu : u ≤ b) (e : ℝ) : h.core n c (u, e) = 0 := by
  obtain ⟨hl, hq, hs⟩ := h.zero u hu
  simp [core, coreGap, hl, hq, hs]

private lemma core_agrees (hc : ∀ x ≥ a, c x = x) :
    ∀ᶠ e : ℝ in 𝓝 0, ∀ u ∈ Icc a 1, h.core n c (u, e) = h.core n id (u, e) := by
  have hsmall : ∀ᶠ e : ℝ in 𝓝 0, ∀ z ∈ Icc b 1 ×ˢ Icc (-√a) √a,
      a < h.coreGap id z.1 e z.2 := by
    apply (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
    intro z hz
    have hu : 0 < z.1 := lt_of_lt_of_le (by norm_num : 0 < b) hz.1.1
    have hl := h.smooth_linear.continuous
    have hq := h.smooth_square.continuous
    have hd : ContinuousAt (fun p : ℝ × ℝ × ℝ => h.coreGap id p.2.1 p.1 p.2.2) (0, z) := by
      unfold coreGap
      fun_prop (disch := exact hu.ne')
    apply hd.eventually (lt_mem_nhds _)
    simp only [coreGap, id_eq, mul_zero, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    have hs : z.2 ^ 2 ≤ a := by
      nlinarith [hz.2.1, hz.2.2, Real.sq_sqrt (by norm_num : 0 ≤ a)]
    rw [lt_sub_comm, div_lt_iff₀ hu]
    linarith [hz.1.1]
  filter_upwards [hsmall] with e he u hu
  by_cases hub : u ≤ b
  · rw [h.core_zero_left n hub, h.core_zero_left n hub]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (by linarith [Real.sqrt_nonneg a] : -√a ≤ √a)] at hx
  have hmem : (u, x) ∈ Icc b 1 ×ˢ Icc (-√a) √a := ⟨⟨le_of_not_ge hub, hu.2⟩, hx⟩
  have hf (s : ℝ) : h.coreGap c u s x = h.coreGap id u s x := by simp [coreGap, hc u hu.1]
  simp only [hf, hc _ (he (u, x) hmem).le, hc _ (hsmall.self_of_nhds (u, x) hmem).le, id_eq]

/-- For small amplitudes and endpoint displacements the gap factor on either wing
exceeds `1/10` uniformly for both parameters in `[1/10,1]`. -/
lemma wing_tube : ∀ᶠ p : ℝ × P in 𝓝 0, ∀ z ∈ Icc a 1 ×ˢ Icc a 1,
    a < h.factor id z.1 z.2 p.1 (√z.2 + p.2.1) ∧
    a < h.factor id z.1 z.2 p.1 (-(√z.2 + p.2.2)) := by
  apply (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
  intro z hz
  have hu := lt_of_lt_of_le (by norm_num : 0 < a) hz.1.1
  have hv := lt_of_lt_of_le (by norm_num : 0 < a) hz.2.1
  have hl := (smooth_meanSlope h.smooth_linear).continuous
  have hq := (smooth_meanSlope h.smooth_square).continuous
  have h1 : ContinuousAt (fun p : (ℝ × P) × P =>
      h.factor id p.2.1 p.2.2 p.1.1 (√p.2.2 + p.1.2.1)) (0, z) := by
    unfold factor
    fun_prop (disch := exact (mul_pos hu hv).ne')
  have h2 : ContinuousAt (fun p : (ℝ × P) × P =>
      h.factor id p.2.1 p.2.2 p.1.1 (-(√p.2.2 + p.1.2.2))) (0, z) := by
    unfold factor
    fun_prop (disch := exact (mul_pos hu hv).ne')
  have hbig : a < z.2 / (z.1 * z.2) := by
    rw [lt_div_iff₀ (mul_pos hu hv)]
    nlinarith [mul_le_mul_of_nonneg_right hz.1.2 hv.le]
  exact (h1.eventually (lt_mem_nhds (by simpa [factor, Real.sq_sqrt hv.le] using hbig))).and
    (h2.eventually (lt_mem_nhds (by simpa [factor, Real.sq_sqrt hv.le] using hbig)))

private lemma kernel_agrees (hc : ∀ x ≥ a, c x = x) :
    ∀ᶠ p : ℝ × P in 𝓝 0, ∀ u ∈ Icc a 1, ∀ v ∈ Icc a 1, ∀ V : P,
      h.changeKernel n c (u, v, p.1, p.2, V) = h.changeKernel n id (u, v, p.1, p.2, V) := by
  filter_upwards [h.wing_tube] with p hp u hu v hv V
  have hf (e x : ℝ) : h.factor c u v e x = h.factor id u v e x := by
    simp [factor, hc u hu.1, hc v hv.1]
  have hg (q : ℝ × P) (W : P)
      (hh : a < h.factor id u v q.1 (√v + q.2.1) ∧
        a < h.factor id u v q.1 (-(√v + q.2.2))) :
      h.wings n c u v q.1 q.2 W = h.wings n id u v q.1 q.2 W := by
    simp only [wings, column, hf, hc v hv.1, hc _ hh.1.le, hc _ hh.2.le, id_eq]
  exact congrArg₂ (· - ·) (hg p V (hp (u, v) ⟨hu, hv⟩))
    (hg 0 0 (h.wing_tube.self_of_nhds (u, v) ⟨hu, hv⟩))

private lemma initial_kernel {u v : ℝ} (hu : u < b) (hv : v < b) (e : ℝ) :
    h.changeKernel n c (u, v, e, 0, 0) = 0 := by
  have he (f : ℝ → ℝ) (hf : ∀ t ≤ b, f t = 0) : meanSlope f (u, v) = 0 := by
    have heq : meanSlope f (u, v) = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hl : v + t * (u - v) < b := by
        rcases le_total u v with huv|huv
        · nlinarith [ht.1]
        · nlinarith [ht.2]
      have hloc : f =ᶠ[𝓝 (v + t * (u - v))] fun _ => 0 :=
        Filter.eventually_of_mem (gt_mem_nhds hl) fun x hx => hf x hx.le
      simpa using hloc.deriv_eq
    simpa using heq
  have h1 := he h.linear fun t ht => (h.zero t ht).1
  have h2 := he h.square fun t ht => (h.zero t ht).2.1
  simp [changeKernel, wings, column, factor, h1, h2, (h.zero u hu.le).2.2]

/-- For each power `n`, both moment equations for the signed meridian wings admit
continuous changes in position and velocity, each bounded by any prescribed `r > 0`
on `[1/10,1]`, for all sufficiently small amplitudes `e`. The displacement starts at zero
and is the primitive of the velocity change. Both changes vanish on an initial interval,
and the velocity change is smooth with derivative bounded by `r` on `(1/10,1)`. -/
theorem exists_wings {r : ℝ} (hr : 0 < r) :
    ∀ᶠ e : ℝ in 𝓝 0, ∃ X V : ℝ → P, Continuous X ∧ Continuous V ∧
      Controlled a r X V ∧ ∀ u ∈ Icc a 1, ‖X u‖ ≤ r ∧ ‖V u‖ ≤ r ∧ X u = (∫ v in a..u, V v) ∧
        (∫ v in a..u, √(u - v) ^ n • h.changeKernel n id (u, v, e, X v, V v)) =
          h.core n id (u, e) := by
  obtain ⟨c, hc, hp, he⟩ := smooth_pos_extension (show 0 < a by norm_num)
  have hz (u v : ℝ) : h.changeKernel n c (u, v, 0, 0, 0) = 0 := by simp [changeKernel]
  obtain ⟨d, hd, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (h.kernel_agrees n he)
  have hs := exists_root_history (show 0 ≤ a by norm_num) (by norm_num) (show a < b by norm_num) n
    (h.smooth_changeKernel n hc hp) (h.regular_changeKernel n hp) hz
    (fun _ hu _ hv => h.initial_kernel n hu hv) (h.smooth_core n hc hp)
    (h.core_zero_parameter n) (fun _ ht => h.core_zero_left n ht) (lt_min hd hr)
  filter_upwards [hs, h.core_agrees n he, Metric.closedBall_mem_nhds (0 : ℝ) hd] with e hsol hg hd'
  obtain ⟨X, V, hX, hV, hctl, hsol⟩ := hsol
  have hctl' : Controlled a r X V :=
    ⟨hctl.smooth, fun u hu => (hctl.bound u hu).trans (min_le_right _ _), hctl.initial⟩
  refine ⟨X, V, hX, hV, hctl', fun u hu => ?_⟩
  obtain ⟨hx, hv, hi, hint⟩ := hsol u hu
  refine ⟨hx.trans (min_le_right _ _), hv.trans (min_le_right _ _), hi, ?_⟩
  rw [← hg u hu, ← hint]
  apply intervalIntegral.integral_congr
  intro v hv'
  rw [uIcc_of_le hu.1] at hv'
  have hv1 := Icc_subset_Icc_right hu.2 hv'
  have hm : (e, X v) ∈ Metric.closedBall (0 : ℝ × P) d := by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_mk]
    exact max_le (by simpa [Metric.mem_closedBall] using hd')
      ((hsol v hv1).1.trans (min_le_left _ _))
  exact congrArg (fun y : P => √(u - v) ^ n • y) (hball hm u hu v hv1 (V v)).symm

end Offset

/-- The cut parameter of a slope `s`. -/
def cutParam (s : ℝ) := (1 + s ^ 2)⁻¹

/-- A smooth intercept perturbation supported near the parameter `1/3`. -/
def interceptBump : ContDiffBump (1 / 3 : ℝ) := ⟨1 / 48, 1 / 24, by norm_num, by norm_num⟩

/-- The intercept bump is locally zero outside `(1/5,1/2)`. -/
lemma bump_zero_near {u : ℝ} (hu : u ≤ b ∨ 1 / 2 ≤ u) :
    (⇑interceptBump) =ᶠ[𝓝 u] 0 := by
  have h : interceptBump.rOut < dist u (1 / 3) := by
    rw [Real.dist_eq]
    change 1 / 24 < |u - 1 / 3|
    rcases hu with h|h
    · exact lt_abs.mpr (Or.inr (by linarith))
    · exact lt_abs.mpr (Or.inl (by linarith))
  filter_upwards [((continuous_id.dist continuous_const).continuousAt.eventually
    (lt_mem_nhds h))] with t ht using interceptBump.zero_of_le_dist ht.le

/-- Multiplying a smooth function locally zero at each point outside `(1/5,1/2)`
by the slope `√(1 / u - 1)` gives a smooth function of `u`. -/
lemma bump_smooth {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hz : ∀ u : ℝ, u ≤ b ∨ 1 / 2 ≤ u → w =ᶠ[𝓝 u] 0) :
    ContDiff ℝ ∞ (fun u => √(1 / u - 1) * w u) := by
  apply contDiff_iff_contDiffAt.mpr
  intro u
  by_cases h : u ≤ b ∨ 1 / 2 ≤ u
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hz u h] with t ht
    simp [ht]
  push Not at h
  have hu : 0 < u := by linarith [h.1]
  have hne : 1 / u - 1 ≠ 0 := (sub_pos.mpr ((lt_div_iff₀ hu).mpr (by linarith [h.2]))).ne'
  exact (((contDiffAt_const.div contDiffAt_id hu.ne').sub contDiffAt_const).sqrt hne).mul
    hw.contDiffAt

/-- The coefficients for the bump intercept at `u = 1 / (1 + s²)`. -/
def bumpOffset : Offset where
  linear u := √(1 / u - 1) * interceptBump u
  square u := interceptBump u ^ 2
  shift u := -2 * u ^ 2 * (√(1 / u - 1) * deriv (⇑interceptBump) u)
  smooth_linear := bump_smooth interceptBump.contDiff (fun _ hu => bump_zero_near hu)
  smooth_square := interceptBump.contDiff.pow 2
  smooth_shift := by
    have hd := (contDiff_infty_iff_deriv.mp (interceptBump.contDiff (n := ⊤))).2
    have he := bump_smooth hd (fun _ hu => by simpa using (bump_zero_near hu).deriv)
    exact (by fun_prop : ContDiff ℝ ∞ (fun u : ℝ => -2 * u ^ 2)).mul he
  zero := by
    intro u hu
    have hz := bump_zero_near (Or.inl hu)
    simp [hz.self_of_nhds, hz.deriv_eq]

/-- The signed intercept of the cut of slope `s` and amplitude `e`. -/
def intercept (e s : ℝ) := e * interceptBump (cutParam s)

/-- The intercept vanishes at slopes zero and three, and equals the amplitude at `√2`. -/
theorem intercept_values (e : ℝ) :
    intercept e 0 = 0 ∧ intercept e 3 = 0 ∧ intercept e (√2) = e := by
  have h0 := bump_zero_near (u := cutParam 0) (Or.inr (by norm_num [cutParam]))
  have h3 := bump_zero_near (u := cutParam 3) (Or.inl (by norm_num [cutParam]))
  have h2 : cutParam (√2) = 1 / 3 := by norm_num [cutParam, Real.sq_sqrt]
  have he := interceptBump.one_of_mem_closedBall
    (Metric.mem_closedBall_self interceptBump.rIn_pos.le)
  simp only [intercept, h0.self_of_nhds, h3.self_of_nhds, h2, he, Pi.zero_apply, mul_zero,
    mul_one, and_self]

/-- On nonnegative slopes, the derivative of the intercept is the amplitude times the
shift coefficient, and the two squared-height coefficients are `s h` and `h²`. -/
theorem intercept_data (e : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (intercept e) (e * bumpOffset.shift (cutParam s)) s ∧
    e * bumpOffset.linear (cutParam s) = s * intercept e s ∧
    e ^ 2 * bumpOffset.square (cutParam s) = intercept e s ^ 2 := by
  have hu : √(1 / cutParam s - 1) = s := by
    simp [cutParam, add_comm, Real.sqrt_sq hs]
  have hder : HasDerivAt cutParam (-2 * cutParam s ^ 2 * s) s := by
    have h := (((hasDerivAt_id' s).pow 2).const_add 1).inv
      (show 1 + s ^ 2 ≠ (0 : ℝ) by positivity)
    convert h using 1
    · rfl
    · simp [cutParam]; ring
  have h := ((interceptBump.contDiff (n := ⊤)).differentiable (by simp) (cutParam s)).hasDerivAt
  refine ⟨?_, ?_, ?_⟩
  · convert (h.comp s hder).const_mul e using 1
    · rfl
    · simp only [bumpOffset, hu]; ring
  · simp only [intercept, bumpOffset, hu]; ring
  · simp only [intercept, bumpOffset, mul_pow]

end MathlibExt.Geometry.UlamWanted.Ulam
