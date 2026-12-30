/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Piecewise
import MathlibExt.Analysis.ODE.MaximalSolution

/-!
# Rolling-carpet release rates

The theorem `WantedExt.Biology.RollingCarpetWanted.exists_criticalReleaseRate` establishes a
positive finite release threshold. The proof constructs profiles between lower and upper
solutions and bounds the density of any wave. The infimum of the admissible rates gives
the threshold, and its limits follow from the density bounds and monotonicity in width.
-/

@[expose] public section

namespace WantedExt.Biology.RollingCarpetWanted

open Filter Topology

/-- Assumptions (H3)–(H5) of Almeida, Leculier and Vauchelet on a reaction term `g(f, m)` (female
density `f ∈ [0, 1]`, sterile-male density `m ≥ 0`), with `0 < α < 1`, female death rate `μ > 0` and
sterile-male death rate `μs > 0`: `g` is `C¹` on `[0, 1] × [0, ∞)`;
`g(0, 0) = g(α, 0) = g(1, 0) = 0`, the one-sided derivatives of `f ↦ g(f, 0)` satisfy
`∂_f g(0, 0) < 0`, `∂_f g(1, 0) < 0` and `∂_f g(α, 0) > 0`, `g(f, 0) < 0` for `0 < f < α`,
`g(f, 0) > 0` for `α < f < 1`, and `∫₀¹ g(f, 0) df > 0`; `∂_m g(f, m) < 0` (one-sided at `m = 0`)
for `0 < f ≤ 1` and `m ≥ 0`, and `g(f, m) → -μ f` as `m → ∞` for `f ∈ [0, 1]`; `g` is uniformly
continuous in `m`, uniformly in `f ∈ [0, 1]`; and `g(0, m) = 0` for `m ≥ 0`. The source states the
decrease in `m` for every `f`, which `g(0, m) = 0` rules out at `f = 0`; the sign conditions spell
out its term "bistable". -/
structure IsSterileMaleReaction (g : ℝ → ℝ → ℝ) (α μ μs : ℝ) : Prop where
  alpha_pos : 0 < α
  alpha_lt_one : α < 1
  female_death_pos : 0 < μ
  sterile_death_pos : 0 < μs
  smooth : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => g p.1 p.2)
    (Set.Icc 0 1 ×ˢ Set.Ici 0)
  root_zero : g 0 0 = 0
  root_alpha : g α 0 = 0
  root_one : g 1 0 = 0
  stable_zero : derivWithin (fun f => g f 0) (Set.Icc 0 1) 0 < 0
  stable_one : derivWithin (fun f => g f 0) (Set.Icc 0 1) 1 < 0
  unstable_alpha : 0 < derivWithin (fun f => g f 0) (Set.Icc 0 1) α
  negative_below_alpha : ∀ f ∈ Set.Ioo 0 α, g f 0 < 0
  positive_above_alpha : ∀ f ∈ Set.Ioo α 1, 0 < g f 0
  invasion : 0 < ∫ f in (0 : ℝ)..1, g f 0
  reproduction_decreases : ∀ f ∈ Set.Ioc 0 1, ∀ m ∈ Set.Ici 0,
    derivWithin (g f) (Set.Ici 0) m < 0
  saturation : ∀ f ∈ Set.Icc 0 1, Tendsto (g f) atTop (𝓝 (-μ * f))
  uniform_in_sterile_density : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ f ∈ Set.Icc 0 1, ∀ m₁ ∈ Set.Ici 0, ∀ m₂ ∈ Set.Ici 0,
      |m₁ - m₂| < δ → |g f m₁ - g f m₂| < ε
  zero_female_density : ∀ m ∈ Set.Ici 0, g 0 m = 0

/-- A solution of the moving-frame system (P₂) of Almeida, Leculier and Vauchelet with speed `c`,
carpet `(0, L)`, release rate `M` and sterile-male death rate `μs`: profiles `f` and `m` with `f` of
class `C²`, `m` of class `C¹` and `C²` off `{0, L}`, `0 ≤ f ≤ 1` and `0 ≤ m ≤ M / μs`, such that
`-c f' - f'' = g(f, m)` on `ℝ`, `-c m' - m'' = M 𝟙_(0, L) - μs m` off `x = 0` and `x = L`,
`f(-∞) = 1`, `f(+∞) = 0` and `m(±∞) = 0`. The bounds and limits of `m` follow Proposition 8; no
monotonicity of `f` is imposed. -/
def IsRollingCarpetWave (g : ℝ → ℝ → ℝ) (μs c L M : ℝ) (f m : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ ContDiff ℝ 1 m ∧
    ContDiffOn ℝ 2 m ({0, L} : Set ℝ)ᶜ ∧
    (∀ x, f x ∈ Set.Icc 0 1 ∧ m x ∈ Set.Icc 0 (M / μs)) ∧
    (∀ x, -c * deriv f x - deriv (deriv f) x = g (f x) (m x)) ∧
    (∀ x, x ≠ 0 → x ≠ L →
      -c * deriv m x - deriv (deriv m) x =
        (Set.Ioo 0 L).indicator (fun _ => M) x - μs * m x) ∧
    Tendsto f atBot (𝓝 1) ∧ Tendsto f atTop (𝓝 0) ∧
    Tendsto m atBot (𝓝 0) ∧ Tendsto m atTop (𝓝 0)

open MeasureTheory

private noncomputable def carpetKernel (r s x : ℝ) : ℝ :=
  Real.exp (min (r * x) (-s * x)) / (r + s)

private lemma continuous_carpetKernel (r s : ℝ) : Continuous (carpetKernel r s) :=
  (Real.continuous_exp.comp ((continuous_const.mul continuous_id).min
    (continuous_const.mul continuous_id))).div_const _

private lemma carpetKernel_of_nonpos {r s x : ℝ} (hr : 0 < r) (hs : 0 < s) (hx : x ≤ 0) :
    carpetKernel r s x = Real.exp (r * x) / (r + s) := by
  unfold carpetKernel
  rw [min_eq_left]
  exact (mul_nonpos_of_nonneg_of_nonpos hr.le hx).trans
    (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hs.le) hx)

private lemma carpetKernel_of_nonneg {r s x : ℝ} (hr : 0 < r) (hs : 0 < s) (hx : 0 ≤ x) :
    carpetKernel r s x = Real.exp (-s * x) / (r + s) := by
  unfold carpetKernel
  rw [min_eq_right]
  exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) hx).trans
    (mul_nonneg hr.le hx)

private noncomputable def carpetStep (r s x : ℝ) : ℝ :=
  1 / (r * (r + s)) + ∫ t in 0..x, carpetKernel r s t

private lemma hasDerivAt_carpetStep (r s x : ℝ) :
    HasDerivAt (carpetStep r s) (carpetKernel r s x) x := by
  have h := continuous_carpetKernel r s
  exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 x)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).const_add _

private lemma contDiff_carpetStep (r s : ℝ) : ContDiff ℝ 1 (carpetStep r s) := by
  rw [contDiff_one_iff_deriv, funext fun x => (hasDerivAt_carpetStep r s x).deriv]
  exact ⟨fun x => (hasDerivAt_carpetStep r s x).differentiableAt, continuous_carpetKernel r s⟩

private lemma carpetStep_of_nonpos {r s x : ℝ} (hr : 0 < r) (hs : 0 < s) (hx : x ≤ 0) :
    carpetStep r s x = Real.exp (r * x) / (r * (r + s)) := by
  let p (t : ℝ) := Real.exp (r * t) / (r * (r + s))
  have hp (t : ℝ) : HasDerivAt p (Real.exp (r * t) / (r + s)) t := by
    have h := ((hasDerivAt_const_mul (x := t) r).exp).div_const (r * (r + s))
    convert h using 1
    field_simp
  have hderiv (t : ℝ) (ht : t ∈ Set.uIcc 0 x) :
      HasDerivAt p (carpetKernel r s t) t :=
    carpetKernel_of_nonpos hr hs ((Set.uIcc_of_ge hx ▸ ht).2) ▸ hp t
  rw [carpetStep, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_carpetKernel r s).intervalIntegrable 0 x)]
  simp [p]

private lemma carpetStep_of_nonneg {r s x : ℝ} (hr : 0 < r) (hs : 0 < s) (hx : 0 ≤ x) :
    carpetStep r s x = 1 / (r * s) - Real.exp (-s * x) / (s * (r + s)) := by
  let p (t : ℝ) := 1 / (r * s) - Real.exp (-s * t) / (s * (r + s))
  have hp (t : ℝ) : HasDerivAt p (Real.exp (-s * t) / (r + s)) t := by
    have h := (((hasDerivAt_const_mul (x := t) (-s)).exp).div_const (s * (r + s))).const_sub
      (1 / (r * s))
    convert h using 1
    field_simp
  have hderiv (t : ℝ) (ht : t ∈ Set.uIcc 0 x) :
      HasDerivAt p (carpetKernel r s t) t :=
    carpetKernel_of_nonneg hr hs ((Set.uIcc_of_le hx ▸ ht).1)
      ▸ hp t
  rw [carpetStep, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_carpetKernel r s).intervalIntegrable 0 x)]
  simp only [p, mul_zero, Real.exp_zero]
  field_simp
  ring

private lemma carpetStep_equation {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {x : ℝ} (hx : x ≠ 0) :
    -(s - r) * deriv (carpetStep r s) x - deriv (deriv (carpetStep r s)) x +
      (r * s) * carpetStep r s x = if 0 < x then 1 else 0 := by
  rw [funext fun y => (hasDerivAt_carpetStep r s y).deriv]
  rcases lt_or_gt_of_ne hx with h | h
  · have heq : carpetKernel r s =ᶠ[𝓝 x] fun t => Real.exp (r * t) / (r + s) := by
      filter_upwards [eventually_lt_nhds h] with t ht
      exact carpetKernel_of_nonpos hr hs ht.le
    rw [heq.deriv_eq, (((hasDerivAt_const_mul r).exp).div_const (r + s)).deriv,
      carpetKernel_of_nonpos hr hs h.le, carpetStep_of_nonpos hr hs h.le, ite_eq_right h.not_gt]
    field_simp
    ring
  · have heq : carpetKernel r s =ᶠ[𝓝 x] fun t => Real.exp (-s * t) / (r + s) := by
      filter_upwards [eventually_gt_nhds h] with t ht
      exact carpetKernel_of_nonneg hr hs ht.le
    rw [heq.deriv_eq, (((hasDerivAt_const_mul (-s)).exp).div_const (r + s)).deriv,
      carpetKernel_of_nonneg hr hs h.le, carpetStep_of_nonneg hr hs h.le, ite_eq_left h]
    field_simp
    ring

private lemma carpetStep_limits {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Tendsto (carpetStep r s) atBot (𝓝 0) ∧
      Tendsto (carpetStep r s) atTop (𝓝 (1 / (r * s))) := by
  constructor
  · have h := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hr)).div_const
      (r * (r + s))
    rw [zero_div] at h
    refine h.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    exact (carpetStep_of_nonpos hr hs hx).symm
  · have hdecay := Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hs))
    have h := (tendsto_const_nhds (x := 1 / (r * s))).sub (hdecay.div_const (s * (r + s)))
    rw [zero_div, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact (carpetStep_of_nonneg hr hs hx).symm

private noncomputable def carpetDensity (r s L M x : ℝ) : ℝ :=
  M * (carpetStep r s x - carpetStep r s (x - L))

private lemma carpetDensity_eq_integral (r s L M x : ℝ) :
    carpetDensity r s L M x = M * ∫ t in (x - L)..x, carpetKernel r s t := by
  rw [carpetDensity, carpetStep, carpetStep, add_sub_add_left_eq_sub]
  have h := continuous_carpetKernel r s
  congr 1
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable 0 (x - L)) (h.intervalIntegrable (x - L) x)]
  ring

private lemma carpetDensity_le {r s L M : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (x : ℝ) :
    carpetDensity r s L M x ≤ M * L / (r + s) := by
  rw [carpetDensity_eq_integral, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hM
  have hx : x - L ≤ x := sub_le_self _ hL
  have h := continuous_carpetKernel r s
  calc
    _ ≤ ∫ _ in (x - L)..x, 1 / (r + s) := by
      apply intervalIntegral.integral_mono_on hx (h.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)
      intro t _
      apply div_le_div_of_nonneg_right _ (add_pos hr hs).le
      rcases le_total t 0 with ht | ht
      · rw [min_eq_left ((mul_nonpos_of_nonneg_of_nonpos hr.le ht).trans
          (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hs.le) ht))]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hr.le ht)
      · rw [min_eq_right ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) ht).trans
          (mul_nonneg hr.le ht))]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) ht)
    _ = _ := by simp [intervalIntegral.integral_const, div_eq_mul_inv]

private lemma contDiffAt_carpetStep {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {x : ℝ} (hx : x ≠ 0) : ContDiffAt ℝ 2 (carpetStep r s) x := by
  rcases lt_or_gt_of_ne hx with h | h
  · apply (show ContDiffAt ℝ 2 (fun t => Real.exp (r * t) / (r * (r + s))) x by
      fun_prop).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds h] with t ht
    exact carpetStep_of_nonpos hr hs ht.le
  · apply (show ContDiffAt ℝ 2
      (fun t => 1 / (r * s) - Real.exp (-s * t) / (s * (r + s))) x by
      fun_prop).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds h] with t ht
    exact carpetStep_of_nonneg hr hs ht.le

private lemma carpetDensity_smooth {r s L M : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ContDiff ℝ 1 (carpetDensity r s L M) ∧
      ContDiffOn ℝ 2 (carpetDensity r s L M) ({0, L} : Set ℝ)ᶜ := by
  have h : ContDiff ℝ 1 (carpetStep r s) := contDiff_carpetStep r s
  have hshift : ContDiff ℝ 1 (fun x : ℝ => x - L) := contDiff_id.sub contDiff_const
  refine ⟨contDiff_const.mul (h.sub (h.comp hshift)), ?_⟩
  intro x hx
  have h0 : x ≠ 0 := fun h => hx (by simp [h])
  have hL : x ≠ L := fun h => hx (by simp [h])
  have ht : ContDiffAt ℝ 2 (fun t : ℝ => t - L) x := (contDiff_id.sub contDiff_const).contDiffAt
  exact (contDiffAt_const.mul ((contDiffAt_carpetStep hr hs h0).sub
    ((contDiffAt_carpetStep hr hs (sub_ne_zero.mpr hL)).comp x ht))).contDiffWithinAt

private lemma second_carpetDensity {r s L M x : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hLp : 0 < L) (h0 : x ≠ 0) (hL : x ≠ L) :
    -(s - r) * deriv (carpetDensity r s L M) x -
      deriv (deriv (carpetDensity r s L M)) x + (r * s) * carpetDensity r s L M x =
        (Set.Ioo 0 L).indicator (fun _ => M) x := by
  have hshift (y : ℝ) : HasDerivAt (fun t : ℝ => t - L) 1 y := (hasDerivAt_id y).sub_const L
  have hfirst (y : ℝ) :
      HasDerivAt (carpetDensity r s L M)
        (M * (deriv (carpetStep r s) y - deriv (carpetStep r s) (y - L))) y := by
    have hp (t : ℝ) := (hasDerivAt_carpetStep r s t).differentiableAt.hasDerivAt
    change HasDerivAt (fun t => M * (carpetStep r s t - carpetStep r s (t - L))) _ y
    simpa only [Pi.sub_apply, mul_one, Function.comp_def] using
      ((hp y).sub ((hp (y - L)).comp y (hshift y))).const_mul M
  have hsmooth (t : ℝ) (ht : t ≠ 0) :
      HasDerivAt (deriv (carpetStep r s)) (deriv (deriv (carpetStep r s)) t) t :=
    ((contDiffAt_carpetStep hr hs ht).derivWithin
      (m := 1) (by decide) |>.differentiableAt one_ne_zero).hasDerivAt
  have hsecond : HasDerivAt (deriv (carpetDensity r s L M))
      (M * (deriv (deriv (carpetStep r s)) x - deriv (deriv (carpetStep r s)) (x - L))) x := by
    rw [funext fun y => (hfirst y).deriv]
    simpa only [Pi.sub_apply, mul_one, Function.comp_def] using
      ((hsmooth x h0).sub
        ((hsmooth (x - L) (sub_ne_zero.mpr hL)).comp x (hshift x))).const_mul M
  rw [(hfirst x).deriv, hsecond.deriv, carpetDensity]
  calc
    _ = M * ((if 0 < x then (1 : ℝ) else 0) - (if 0 < x - L then 1 else 0)) := by
      rw [← carpetStep_equation hr hs h0, ← carpetStep_equation hr hs (sub_ne_zero.mpr hL)]
      ring
    _ = _ := by
      by_cases hx : 0 < x
      · by_cases ht : x < L
        · have : ¬ 0 < x - L := by linarith
          simp [hx, ht, this, Set.indicator_of_mem]
        · have : 0 < x - L := sub_pos.mpr (lt_of_le_of_ne (le_of_not_gt ht) hL.symm)
          simp [hx, ht, this]
      · have hxL : ¬ 0 < x - L := by linarith
        simp [hx, hxL]

private lemma carpetDensity_limits {r s L M : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Tendsto (carpetDensity r s L M) atBot (𝓝 0) ∧
      Tendsto (carpetDensity r s L M) atTop (𝓝 0) := by
  obtain ⟨hbot, htop⟩ := carpetStep_limits hr hs
  have hB : Tendsto (fun x : ℝ => x - L) atBot atBot :=
    tendsto_atBot_add_const_right _ (-L) tendsto_id
  have hT : Tendsto (fun x : ℝ => x - L) atTop atTop :=
    tendsto_atTop_add_const_right _ (-L) tendsto_id
  change Tendsto (fun x => M * (carpetStep r s x - carpetStep r s (x - L))) atBot (𝓝 0) ∧
    Tendsto (fun x => M * (carpetStep r s x - carpetStep r s (x - L))) atTop (𝓝 0)
  exact ⟨by simpa [Function.comp_def] using (hbot.sub (hbot.comp hB)).const_mul M,
    by simpa [Function.comp_def] using (htop.sub (htop.comp hT)).const_mul M⟩

private lemma eventually_lt_const {u : ℝ → ℝ} (hu : Continuous u) {x b : ℝ}
    (h : u x < b) : ∀ᶠ y in 𝓝 x, u y < b :=
  (hu.continuousAt (x := x)).eventually_lt continuousAt_const h

private lemma eventually_const_lt {u : ℝ → ℝ} (hu : Continuous u) {x b : ℝ}
    (h : b < u x) : ∀ᶠ y in 𝓝 x, b < u y :=
  (continuousAt_const (x := x)).eventually_lt hu.continuousAt h

private lemma exists_global_max_of_pos_and_limits {u : ℝ → ℝ} (hu : Continuous u)
    (hbot : ∀ b > 0, ∀ᶠ x in atBot, u x < b) (htop : ∀ b > 0, ∀ᶠ x in atTop, u x < b)
    {z : ℝ} (hz : 0 < u z) :
    ∃ x, 0 < u x ∧ IsMaxOn u Set.univ x := by
  obtain ⟨a, ha⟩ := eventually_atBot.mp (hbot (u z) hz)
  obtain ⟨b, hb⟩ := eventually_atTop.mp (htop (u z) hz)
  have hzmem : z ∈ Set.Icc (min a z) (max b z) := ⟨min_le_right _ _, le_max_right _ _⟩
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMaxOn ⟨z, hzmem⟩ hu.continuousOn
  refine ⟨x, hz.trans_le (hx hzmem), ?_⟩
  intro y _
  by_cases h : y ∈ Set.Icc (min a z) (max b z)
  · exact hx h
  · simp only [Set.mem_Icc, not_and_or, not_le] at h
    rcases h with h | h
    · exact (ha y (h.le.trans (min_le_left _ _))).le.trans (hx hzmem)
    · exact (hb y ((le_max_left _ _).trans h.le)).le.trans (hx hzmem)

private lemma linear_nonpos {u : ℝ → ℝ} {c k : ℝ} (hk : 0 < k) (hu : ContDiff ℝ 1 u)
    (hbot : ∀ b > 0, ∀ᶠ x in atBot, u x < b) (htop : ∀ b > 0, ∀ᶠ x in atTop, u x < b)
    {S : Set ℝ} (hS : S.Finite)
    (hineq : ∀ x ∉ S, 0 ≤ deriv (deriv u) x + c * deriv u x - k * u x) :
    ∀ x, u x ≤ 0 := by
  intro z
  by_contra! hz
  obtain ⟨x, hx, hmax⟩ := exists_global_max_of_pos_and_limits hu.continuous hbot htop hz
  have hd : deriv u x = 0 := (hmax.isLocalMax univ_mem).deriv_eq_zero
  have hv : Continuous (fun t => k * u t - c * deriv u t) :=
    (hu.continuous.const_mul k).sub ((contDiff_one_iff_deriv.mp hu).2.const_mul c)
  have hpos : 0 < k * u x - c * deriv u x := by simpa [hd] using mul_pos hk hx
  have hexc : ∀ᶠ t in 𝓝 x, t ∉ S \ {x} :=
    (hS.sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨a, y, hay, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1
    (hexc.and (eventually_const_lt hv hpos))
  have hxy := hay.2
  have hstrict : StrictMonoOn (deriv u) (Set.Icc x y) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc x y)
      (contDiff_one_iff_deriv.mp hu).2.continuousOn
    intro t ht
    rw [interior_Icc] at ht
    obtain ⟨he, hp⟩ := hsub ⟨hay.1.trans ht.1, ht.2⟩
    have hout : t ∉ S := fun h => he ⟨h, by simp [ht.1.ne']⟩
    change 0 < k * u t - c * deriv u t at hp
    linarith [hineq t hout]
  have hinc : StrictMonoOn u (Set.Icc x y) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc x y) hu.continuous.continuousOn
    intro t ht
    rw [interior_Icc] at ht
    simpa only [hd] using hstrict ⟨le_rfl, hxy.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
  exact (hinc ⟨le_rfl, hxy.le⟩ ⟨hxy.le, le_rfl⟩ hxy).not_ge (hmax (Set.mem_univ y))

private lemma carpetDensity_unique {c μs L : ℝ} {m n : ℝ → ℝ} (hk : 0 < μs)
    (hm : ContDiff ℝ 1 m) (hn : ContDiff ℝ 1 n)
    (hm₂ : ContDiffOn ℝ 2 m ({0, L} : Set ℝ)ᶜ)
    (hn₂ : ContDiffOn ℝ 2 n ({0, L} : Set ℝ)ᶜ)
    (hmb : Tendsto m atBot (𝓝 0)) (hmt : Tendsto m atTop (𝓝 0))
    (hnb : Tendsto n atBot (𝓝 0)) (hnt : Tendsto n atTop (𝓝 0))
    (hEq : ∀ x, x ≠ 0 → x ≠ L →
      -c * deriv m x - deriv (deriv m) x + μs * m x =
        -c * deriv n x - deriv (deriv n) x + μs * n x) : m = n := by
  have comparison {u v : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
      (hu₂ : ContDiffOn ℝ 2 u ({0, L} : Set ℝ)ᶜ)
      (hv₂ : ContDiffOn ℝ 2 v ({0, L} : Set ℝ)ᶜ)
      (hub : Tendsto u atBot (𝓝 0)) (hut : Tendsto u atTop (𝓝 0))
      (hvb : Tendsto v atBot (𝓝 0)) (hvt : Tendsto v atTop (𝓝 0))
      (heq : ∀ x, x ≠ 0 → x ≠ L →
        -c * deriv u x - deriv (deriv u) x + μs * u x =
          -c * deriv v x - deriv (deriv v) x + μs * v x) : ∀ x, u x ≤ v x := by
    have hdiff (x : ℝ) : deriv (u - v) x = deriv u x - deriv v x :=
      deriv_sub (hu.differentiable one_ne_zero x) (hv.differentiable one_ne_zero x)
    have hineq (x : ℝ) (hx₀ : x ≠ 0) (hxL : x ≠ L) :
        0 ≤ deriv (deriv (u - v)) x + c * deriv (u - v) x - μs * (u - v) x := by
      have hopen : IsOpen ({0, L} : Set ℝ)ᶜ :=
        (isClosed_singleton.union isClosed_singleton).isOpen_compl
      have hmem : ({0, L} : Set ℝ)ᶜ ∈ 𝓝 x := hopen.mem_nhds (by simp [hx₀, hxL])
      have hsecond {w : ℝ → ℝ} (hw : ContDiffOn ℝ 2 w ({0, L} : Set ℝ)ᶜ) :
          DifferentiableAt ℝ (deriv w) x :=
        ((hw.contDiffAt hmem).derivWithin (m := 1) (by decide)).differentiableAt one_ne_zero
      rw [funext hdiff, deriv_fun_sub (hsecond hu₂) (hsecond hv₂)]
      change 0 ≤ _ + _ - μs * (u x - v x)
      linarith [heq x hx₀ hxL]
    have hb : Tendsto (u - v) atBot (𝓝 0) := by
      change Tendsto (fun t => u t - v t) atBot (𝓝 0)
      simpa using hub.sub hvb
    have ht : Tendsto (u - v) atTop (𝓝 0) := by
      change Tendsto (fun t => u t - v t) atTop (𝓝 0)
      simpa using hut.sub hvt
    have hineq' (x : ℝ) (hx : x ∉ ({0, L} : Set ℝ)) :
        0 ≤ deriv (deriv (u - v)) x + c * deriv (u - v) x - μs * (u - v) x :=
      hineq x (fun h => hx (by simp [h])) (fun h => hx (by simp [h]))
    exact fun x => sub_nonpos.mp (linear_nonpos hk (hu.sub hv) (tendsto_order.1 hb).2
      (tendsto_order.1 ht).2 (by simp) hineq' x)
  exact funext fun x => le_antisymm (comparison hm hn hm₂ hn₂ hmb hmt hnb hnt hEq x)
    (comparison hn hm hn₂ hm₂ hnb hnt hmb hmt (fun y h₀ hL => (hEq y h₀ hL).symm) x)

private lemma exists_carpet_roots (c : ℝ) {μs : ℝ} (hμs : 0 < μs) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ s - r = c ∧ r * s = μs ∧ r + s = Real.sqrt (c ^ 2 + 4 * μs) := by
  let d := Real.sqrt (c ^ 2 + 4 * μs)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hd₂ : d ^ 2 = c ^ 2 + 4 * μs := Real.sq_sqrt (by positivity)
  have hlt : |c| < d := by
    by_contra! h
    have := pow_le_pow_left₀ hd h 2
    rw [sq_abs] at this
    linarith
  have h₁ : c < d := (le_abs_self c).trans_lt hlt
  have h₂ : -c < d := (neg_le_abs c).trans_lt hlt
  exact ⟨(d - c) / 2, (d + c) / 2, by linarith, by linarith, by ring,
    by nlinarith only [hd₂], by ring⟩

private lemma sterile_profile_bound {g : ℝ → ℝ → ℝ} {μs c L M : ℝ} {f m : ℝ → ℝ}
    (hμs : 0 < μs) (hL : 0 < L) (hM : 0 ≤ M) (hw : IsRollingCarpetWave g μs c L M f m) :
    ∀ x, m x ≤ M * L / Real.sqrt (c ^ 2 + 4 * μs) := by
  obtain ⟨r, s, hr, hs, hc, hrs, hsum⟩ := exists_carpet_roots c hμs
  obtain ⟨_, hm₁, hm₂, _, _, hode, _, _, hmb, hmt⟩ := hw
  obtain ⟨hn₁, hn₂⟩ := carpetDensity_smooth (L := L) (M := M) hr hs
  obtain ⟨hnb, hnt⟩ := carpetDensity_limits (L := L) (M := M) hr hs
  have heq : m = carpetDensity r s L M := by
    refine carpetDensity_unique (c := c) hμs hm₁ hn₁ hm₂ hn₂ hmb hmt hnb hnt fun x hx₀ hxL => ?_
    calc
      _ = (Set.Ioo 0 L).indicator (fun _ => M) x := by rw [hode x hx₀ hxL, sub_add_cancel]
      _ = _ := by rw [← hc, ← hrs, second_carpetDensity (M := M) hr hs hL hx₀ hxL]
  rw [heq, ← hsum]
  exact carpetDensity_le hr hs hL.le hM

private lemma exists_right_interval {x : ℝ} {P : ℝ → Prop}
    (h : ∀ᶠ y in 𝓝 x, P y) : ∃ z > x, ∀ y ∈ Set.Icc x z, P y := by
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 h
  obtain ⟨z, hxz, hzb⟩ := exists_between hab.2
  exact ⟨z, hxz, fun y hy => hsub ⟨hab.1.trans_le hy.1, hy.2.trans_lt hzb⟩⟩

private lemma exists_last_level {f : ℝ → ℝ} (hf : Continuous f)
    (hbot : Tendsto f atBot (𝓝 1)) (htop : Tendsto f atTop (𝓝 0))
    {b : ℝ} (hb : 0 < b) (hb₁ : b < 1) :
    ∃ x, f x = b ∧ ∀ y > x, f y < b := by
  obtain ⟨a, ha⟩ := eventually_atBot.mp ((tendsto_order.1 hbot).1 b hb₁)
  obtain ⟨d, hd⟩ := eventually_atTop.mp ((tendsto_order.1 htop).2 b hb)
  let S := f ⁻¹' ({b} : Set ℝ)
  have hclosed : IsClosed S := isClosed_singleton.preimage hf
  have hne : S.Nonempty := by
    have had : a ≤ max a d := le_max_left _ _
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc' had hf.continuousOn
      ⟨(hd _ (le_max_right _ _)).le, (ha a le_rfl).le⟩
    exact ⟨x, hx⟩
  have hbound : BddAbove S := ⟨d, fun y hy => le_of_not_ge fun hdy =>
    (hd y hdy).ne (Set.mem_singleton_iff.mp hy)⟩
  refine ⟨sSup S, hclosed.csSup_mem hne hbound, ?_⟩
  intro y hy
  by_contra! hfy
  have hyd : y ≤ max y d := le_max_left _ _
  obtain ⟨z, hz, hzf⟩ := intermediate_value_Icc' hyd hf.continuousOn
    ⟨(hd _ (le_max_right _ _)).le, hfy⟩
  exact (hy.trans_le hz.1).not_ge (le_csSup hbound hzf)

private lemma no_wave_of_energy {f Q q : ℝ → ℝ} {b c : ℝ} (hc : c ≤ 0)
    (hb : 0 < b) (hb₁ : b < 1) (hqb : 0 < q b)
    (hQ : ∀ z, HasDerivAt Q (q z) z)
    (hpeak : ∀ z ∈ Set.Ico 0 b, Q z < Q b)
    (hf : ContDiff ℝ 2 f) (hfr : ∀ x, f x ∈ Set.Icc 0 1)
    (hbot : Tendsto f atBot (𝓝 1)) (htop : Tendsto f atTop (𝓝 0))
    (hineq : ∀ x, deriv (deriv f) x + c * deriv f x + q (f x) ≤ 0) : False := by
  let v := deriv f
  have hv : ContDiff ℝ 1 v := hf.deriv'
  have hfd (y : ℝ) : HasDerivAt f (v y) y := (hf.differentiable two_ne_zero y).hasDerivAt
  have hvd (y : ℝ) : HasDerivAt v (deriv v y) y := (hv.differentiable one_ne_zero y).hasDerivAt
  obtain ⟨x, hfx, hbelow⟩ := exists_last_level hf.continuous hbot htop hb hb₁
  have hvx : v x ≤ 0 := by
    by_contra! hpos
    obtain ⟨z, hxz, hp⟩ := exists_right_interval (eventually_const_lt hv.continuous hpos)
    have hinc : StrictMonoOn f (Set.Icc x z) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc x z) hf.continuous.continuousOn
      intro y hy
      rw [interior_Icc] at hy
      exact hp y ⟨hy.1.le, hy.2.le⟩
    exact (hinc ⟨le_rfl, hxz.le⟩ ⟨hxz.le, le_rfl⟩ hxz).not_ge (hfx ▸ (hbelow z hxz).le)
  obtain ⟨z, hxz, hzneg⟩ : ∃ z > x, ∀ y ∈ Set.Ioc x z, v y < 0 := by
    rcases hvx.lt_or_eq with hneg | hzero
    · obtain ⟨z, hxz, hn⟩ := exists_right_interval (eventually_lt_const hv.continuous hneg)
      exact ⟨z, hxz, fun y hy => hn y ⟨hy.1.le, hy.2⟩⟩
    · have hix : deriv v x + c * v x + q (f x) ≤ 0 := hineq x
      rw [hzero, hfx, mul_zero, add_zero] at hix
      have hdx : deriv v x < 0 := by linarith
      have hdcont : Continuous (deriv v) := (contDiff_one_iff_deriv.mp hv).2
      obtain ⟨z, hxz, hn⟩ := exists_right_interval (eventually_lt_const hdcont hdx)
      have hanti : StrictAntiOn v (Set.Icc x z) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc x z) hv.continuous.continuousOn
        intro y hy
        rw [interior_Icc] at hy
        exact hn y ⟨hy.1.le, hy.2.le⟩
      exact ⟨z, hxz, fun y hy => (hanti ⟨le_rfl, hxz.le⟩ ⟨hy.1.le, hy.2⟩ hy.1).trans_eq hzero⟩
  let E (y : ℝ) := (v y) ^ 2 / 2 + Q (f y)
  have hEd (y : ℝ) : HasDerivAt E (v y * (deriv v y + q (f y))) y := by
    have hE' : HasDerivAt E _ y :=
      (((hvd y).pow 2).div_const 2).add ((hQ (f y)).comp y (hfd y))
    convert hE' using 1
    ring
  have hE {y : ℝ} (hxy : x ≤ y) (hneg : ∀ t ∈ Set.Ioo x y, v t ≤ 0) : Q b ≤ E y := by
    have hmono : MonotoneOn E (Set.Icc x y) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc x y)
        (fun t _ => (hEd t).continuousAt.continuousWithinAt)
        (fun t _ => (hEd t).differentiableAt.differentiableWithinAt)
      intro t ht
      rw [interior_Icc] at ht
      rw [(hEd t).deriv]
      have hvneg := hneg t ht
      have hcv := mul_nonneg_of_nonpos_of_nonpos hc hvneg
      have hi : deriv v t + c * v t + q (f t) ≤ 0 := hineq t
      exact mul_nonneg_of_nonpos_of_nonpos hvneg (by linarith)
    have hinit : Q b ≤ E x := by
      dsimp [E]
      rw [hfx]
      linarith [sq_nonneg (v x)]
    exact hinit.trans (hmono ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy)
  have hneg (y : ℝ) (hxy : x < y) : v y < 0 := by
    by_contra! hy
    let S := {t | z ≤ t ∧ 0 ≤ v t}
    have hzy : z < y := lt_of_not_ge fun hyz => (hzneg y ⟨hxy, hyz⟩).not_ge hy
    have hne : S.Nonempty := ⟨y, hzy.le, hy⟩
    have hbd : BddBelow S := ⟨z, fun t ht => ht.1⟩
    have hcl : IsClosed S := isClosed_Ici.inter (isClosed_Ici.preimage hv.continuous)
    let t := sInf S
    have ht : t ∈ S := hcl.csInf_mem hne hbd
    have hzt : z < t := lt_of_le_of_ne ht.1 fun he =>
      (hzneg z ⟨hxz, le_rfl⟩).not_ge (he.symm ▸ ht.2)
    have hxt := hxz.trans hzt
    have hprior (u : ℝ) (hu : u ∈ Set.Ioo x t) : v u < 0 := by
      rcases le_or_gt u z with huz | hzu
      · exact hzneg u ⟨hu.1, huz⟩
      · exact lt_of_not_ge fun huv => hu.2.not_ge (csInf_le hbd ⟨hzu.le, huv⟩)
    have hvt : v t = 0 := by
      apply le_antisymm _ ht.2
      by_contra! hp
      obtain ⟨a, d, had, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1
        (eventually_const_lt hv.continuous hp)
      obtain ⟨u, hu₁, hu₂⟩ := exists_between (max_lt hxt had.1)
      exact (hprior u ⟨(le_max_left _ _).trans_lt hu₁, hu₂⟩).not_ge
        ((hsub ⟨(le_max_right _ _).trans_lt hu₁, hu₂.trans had.2⟩) : 0 < v u).le
    have h := hE hxt.le fun u hu => (hprior u hu).le
    have hp := hpeak (f t) ⟨(hfr t).1, hbelow t hxt⟩
    change Q b ≤ v t ^ 2 / 2 + Q (f t) at h
    rw [hvt, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, zero_add] at h
    exact hp.not_ge h
  let δ := Real.sqrt (Q b - Q 0)
  have hgap := hpeak 0 ⟨le_rfl, hb⟩
  have hδ : 0 < δ := Real.sqrt_pos.2 (sub_pos.2 hgap)
  have hδ₂ : δ ^ 2 = Q b - Q 0 := Real.sq_sqrt (sub_nonneg.2 hgap.le)
  have hQlim := ((hQ 0).continuousAt.tendsto.comp htop :
    Tendsto (fun t => Q (f t)) atTop (𝓝 (Q 0)))
  obtain ⟨u, hu⟩ := eventually_atTop.1
    ((tendsto_order.1 hQlim).2 ((Q 0 + Q b) / 2) (by linarith))
  let a := max (x + 1) u
  have hx_a : x < a := (lt_add_one x).trans_le (le_max_left _ _)
  have hvbound (t : ℝ) (ht : a ≤ t) : v t ≤ -δ := by
    have hxt := hx_a.trans_le ht
    have hEt := hE hxt.le fun y hy => (hneg y hy.1).le
    have hvneg := hneg t hxt
    have hSt := hu t ((le_max_right _ _).trans ht)
    change v t ^ 2 / 2 + Q (f t) ≥ Q b at hEt
    change Q (f t) < (Q 0 + Q b) / 2 at hSt
    by_contra! hpos
    have hsquare : (-v t) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (neg_nonneg.2 hvneg.le)
      (by linarith) 2
    rw [neg_sq] at hsquare
    linarith only [hEt, hSt, hsquare, hδ₂]
  let F (t : ℝ) := f t + δ * t
  have hF : AntitoneOn F (Set.Ici a) := by
    have hder (t : ℝ) : HasDerivAt F (v t + δ) t := (hfd t).add (hasDerivAt_const_mul δ)
    have hd : Differentiable ℝ F := fun t => (hder t).differentiableAt
    apply antitoneOn_of_deriv_nonpos (convex_Ici a) hd.continuous.continuousOn hd.differentiableOn
    intro t ht
    rw [interior_Ici] at ht
    rw [(hder t).deriv]
    linarith [hvbound t ht.le]
  let w := a + 2 / δ
  have haw : a ≤ w := le_add_of_nonneg_right (div_nonneg (by norm_num) hδ.le)
  have hFwa := hF (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr haw) haw
  have hstep : δ * w = δ * a + 2 := by
    dsimp [w]
    field_simp
  dsimp [F] at hFwa
  linarith [(hfr w).1, (hfr a).2]

private lemma reaction_continuousOn_zero {g : ℝ → ℝ → ℝ} {α μ μs : ℝ}
    (hg : IsSterileMaleReaction g α μ μs) :
    ContinuousOn (fun t => g t 0) (Set.Icc 0 1) :=
  hg.smooth.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ ht => ⟨ht, le_rfl⟩)

private lemma exists_reaction_primitive_peak {g : ℝ → ℝ → ℝ} {α μ μs : ℝ}
    (hg : IsSterileMaleReaction g α μ μs) {b₀ : ℝ} (hb₀ : b₀ < 1) :
    ∃ b ε : ℝ, b₀ < b ∧ 0 < b ∧ b < 1 ∧ 0 < ε ∧
      ∃ q Q : ℝ → ℝ, (∃ K, LipschitzWith K q) ∧ (∀ z, HasDerivAt Q (q z) z) ∧
        (∀ z ∈ Set.Icc 0 1, q z = g z 0 - ε) ∧ 0 < q b ∧
        (∀ z ∈ Set.Ico 0 b, Q z < Q b) := by
  let g₀ := Set.IccExtend (zero_le_one : (0 : ℝ) ≤ 1) (fun x => g x 0)
  have hg₀ : Continuous g₀ :=
    continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp
      (reaction_continuousOn_zero hg))
  have hg₀eq (t : ℝ) (ht : t ∈ Set.Icc 0 1) : g₀ t = g t 0 :=
    Set.IccExtend_of_mem _ _ ht
  let G (t : ℝ) := ∫ x in 0..t, g₀ x
  have hG (t : ℝ) : HasDerivAt G (g₀ t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg₀.intervalIntegrable 0 t)
      hg₀.aestronglyMeasurable.stronglyMeasurableAtFilter hg₀.continuousAt
  have hGc : Continuous G := continuous_iff_continuousAt.mpr fun t => (hG t).continuousAt
  have hG₁ : 0 < G 1 := by
    change 0 < ∫ x in (0 : ℝ)..1, g₀ x
    rw [intervalIntegral.integral_congr (g := fun t => g t 0)]
    · exact hg.invasion
    · intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      exact hg₀eq t ht
  obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1
    (eventually_const_lt hGc hG₁)
  obtain ⟨a, ha, ha₁⟩ := exists_between (max_lt hg.alpha_lt_one hlu.1)
  have hαa : α < a := (le_max_left _ _).trans_lt ha
  have ha₀ : 0 < a := hg.alpha_pos.trans hαa
  have hGa : 0 < G a := hsub ⟨(le_max_right _ _).trans_lt ha, ha₁.trans hlu.2⟩
  obtain ⟨b, hmb, hb₁⟩ := exists_between (max_lt ha₁ hb₀)
  have hab := (le_max_left a b₀).trans_lt hmb
  have hbpos : 0 < b := ha₀.trans hab
  have hanti : AntitoneOn G (Set.Icc 0 α) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 α) hGc.continuousOn
      (fun t _ => (hG t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    rw [(hG t).deriv, hg₀eq t ⟨ht.1.le, (ht.2.trans hg.alpha_lt_one).le⟩]
    exact (hg.negative_below_alpha t ht).le
  have hmono : StrictMonoOn G (Set.Icc α 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc α 1) hGc.continuousOn
    intro t ht
    rw [interior_Icc] at ht
    rw [(hG t).deriv, hg₀eq t ⟨(hg.alpha_pos.trans ht.1).le, ht.2.le⟩]
    exact hg.positive_above_alpha t ht
  have hGaGb : G a < G b :=
    hmono ⟨hαa.le, ha₁.le⟩ ⟨(hαa.trans hab).le, hb₁.le⟩ hab
  obtain ⟨z, hz, hzmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨a, le_rfl, hab.le⟩ hg₀.continuousOn
  have hpos (t : ℝ) (ht : t ∈ Set.Icc a b) : 0 < g₀ t := by
    have hx : t ∈ Set.Ioo α 1 := ⟨hαa.trans_le ht.1, ht.2.trans_lt hb₁⟩
    rw [hg₀eq t ⟨(hg.alpha_pos.trans hx.1).le, hx.2.le⟩]
    exact hg.positive_above_alpha t hx
  let ε := min (g₀ z / 2) ((G b - G a) / 2)
  have hε : 0 < ε := lt_min (half_pos (hpos z hz)) (half_pos (sub_pos.mpr hGaGb))
  have hεg (t : ℝ) (ht : t ∈ Set.Icc a b) : ε < g₀ t := calc
    ε ≤ g₀ z / 2 := min_le_left _ _
    _ < g₀ z := half_lt_self (hpos z hz)
    _ ≤ g₀ t := hzmin ht
  let q (t : ℝ) := g₀ t - ε
  let Q (t : ℝ) := G t - ε * t
  have hQ (t : ℝ) : HasDerivAt Q (q t) t := (hG t).sub (hasDerivAt_const_mul ε)
  have hgdiff : ContDiffOn ℝ 1 (fun t => g t 0) (Set.Icc 0 1) :=
    hg.smooth.comp ((contDiff_id.prodMk contDiff_const).contDiffOn) (fun _ ht => ⟨ht, le_rfl⟩)
  obtain ⟨K, hK⟩ := hgdiff.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 1) isCompact_Icc
  have hlip : LipschitzWith K q := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    let p := Set.projIcc (0 : ℝ) 1 zero_le_one
    change dist (g (p x) 0 - ε) (g (p y) 0 - ε) ≤ (K : ℝ) * dist x y
    rw [dist_sub_right]
    exact (hK.dist_le_mul (x := (p x : ℝ)) (y := (p y : ℝ)) (p x).2 (p y).2).trans
      (mul_le_mul_of_nonneg_left (by
        simpa only [p, Subtype.dist_eq, NNReal.coe_one, one_mul] using
          (LipschitzWith.projIcc (zero_le_one : (0 : ℝ) ≤ 1)).dist_le_mul x y) (by positivity))
  refine ⟨b, ε, (le_max_right a b₀).trans_lt hmb, hbpos, hb₁, hε, q, Q, ⟨K, hlip⟩, hQ,
    fun t ht => ?_, ?_, ?_⟩
  · change g₀ t - ε = g t 0 - ε
    rw [hg₀eq t ht]
  · exact sub_pos.mpr (hεg b ⟨hab.le, le_rfl⟩)
  · intro t ht
    rcases le_or_gt t a with hta | hat
    · have hGta : G t ≤ G a := by
        rcases le_or_gt t α with htα | hαt
        · have hGzero : G 0 = 0 := by simp [G]
          exact (hanti ⟨le_rfl, hg.alpha_pos.le⟩ ⟨ht.1, htα⟩ ht.1).trans
            (hGzero.symm ▸ hGa.le)
        · exact hmono.monotoneOn ⟨hαt.le, (hta.trans ha₁.le)⟩ ⟨hαa.le, ha₁.le⟩ hta
      have hbε : ε * b ≤ ε := mul_le_of_le_one_right hε.le hb₁.le
      have hgap : ε ≤ (G b - G a) / 2 := min_le_right _ _
      have htε := mul_nonneg hε.le ht.1
      dsimp [Q]
      linarith
    · have hQmono : StrictMonoOn Q (Set.Icc a b) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc a b)
          (fun t _ => (hQ t).continuousAt.continuousWithinAt)
        intro t ht
        rw [interior_Icc] at ht
        rw [(hQ t).deriv]
        exact sub_pos.mpr (hεg t ⟨ht.1.le, ht.2.le⟩)
      exact hQmono ⟨hat.le, ht.2.le⟩ ⟨hab.le, le_rfl⟩ ht.2

private lemma exists_sterile_density_lower {g : ℝ → ℝ → ℝ} {α μ μs : ℝ}
    (hg : IsSterileMaleReaction g α μ μs) :
    ∃ δ > 0, ∀ {c L M : ℝ} {f m : ℝ → ℝ}, c ≤ 0 →
      IsRollingCarpetWave g μs c L M f m → ∃ x, δ ≤ m x := by
  obtain ⟨b, ε, _, hb, hb₁, hε, q, Q, _, hQ, hq, hqb, hpeak⟩ :=
    exists_reaction_primitive_peak hg zero_lt_one
  obtain ⟨δ, hδ, hunif⟩ := hg.uniform_in_sterile_density ε hε
  refine ⟨δ, hδ, ?_⟩
  intro c L M f m hc hw
  by_contra! hsmall
  obtain ⟨hf, _, _, hbounds, hode, _, hbot, htop, _, _⟩ := hw
  apply no_wave_of_energy hc hb hb₁ hqb hQ hpeak hf (fun t => (hbounds t).1) hbot htop
  intro t
  have hm := (hbounds t).2.1
  have hclose := hunif (f t) (hbounds t).1 (m t) hm 0 (Set.mem_Ici.mpr le_rfl) (by
    simpa [abs_of_nonneg hm] using hsmall t)
  rw [hq (f t) (hbounds t).1]
  linarith [hode t, (abs_lt.mp hclose).1]

private lemma wave_rate_lower {g : ℝ → ℝ → ℝ} {α μ μs : ℝ}
    (hg : IsSterileMaleReaction g α μ μs) :
    ∃ δ > 0, ∀ c ≤ 0, ∀ L > 0, ∀ M > 0,
      (∃ f m, IsRollingCarpetWave g μs c L M f m) →
        δ * μs ≤ M ∧ δ * Real.sqrt (c ^ 2 + 4 * μs) / L ≤ M := by
  obtain ⟨δ, hδ, h⟩ := exists_sterile_density_lower hg
  refine ⟨δ, hδ, ?_⟩
  intro c hc L hL M hM hw
  obtain ⟨f, m, hw⟩ := hw
  obtain ⟨x, hx⟩ := h hc hw
  refine ⟨(le_div_iff₀ hg.sterile_death_pos).mp (hx.trans (hw.2.2.2.1 x).2.2), ?_⟩
  have hpos : 0 < Real.sqrt (c ^ 2 + 4 * μs) :=
    Real.sqrt_pos.mpr (by positivity [hg.sterile_death_pos])
  exact (div_le_iff₀ hL).2 <| (le_div_iff₀ hpos).1 <|
    hx.trans (sterile_profile_bound hg.sterile_death_pos hL hM.le hw x)

private noncomputable def pastAverage (a : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  (a * Real.exp (-a * x)) * ∫ t in Set.Iic x, Real.exp (a * t) * h t

private lemma integrable_weighted_past {a : ℝ} (ha : 0 < a) {h : ℝ → ℝ}
    (hh : Measurable h) (hunit : ∀ t, h t ∈ Set.Icc 0 1) (x : ℝ) :
    IntegrableOn (fun t => Real.exp (a * t) * h t) (Set.Iic x) := by
  apply (integrableOn_exp_mul_Iic ha x).mono' (by fun_prop)
  exact ae_of_all _ fun t => by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hunit t).1)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (hunit t).2

private lemma pastAverage_const {a : ℝ} (ha : 0 < a) (b : ℝ) :
    pastAverage a (fun _ => b) = fun _ => b := by
  funext x
  rw [pastAverage, integral_mul_const, integral_exp_mul_Iic ha]
  have he : Real.exp (-a * x) * Real.exp (a * x) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  calc
    _ = (Real.exp (-a * x) * Real.exp (a * x)) * b := by field_simp
    _ = _ := by rw [he, one_mul]

private lemma pastAverage_mono {a : ℝ} (ha : 0 < a) {h j : ℝ → ℝ}
    (hh : Measurable h) (hj : Measurable j) (hu : ∀ t, h t ∈ Set.Icc 0 1)
    (ju : ∀ t, j t ∈ Set.Icc 0 1) (hle : h ≤ j) : pastAverage a h ≤ pastAverage a j := by
  intro x
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg ha.le (Real.exp_pos _).le)
  exact setIntegral_mono_on (integrable_weighted_past ha hh hu x)
    (integrable_weighted_past ha hj ju x) measurableSet_Iic
    (fun t _ => mul_le_mul_of_nonneg_left (hle t) (Real.exp_pos _).le)

private lemma pastAverage_unit {a : ℝ} (ha : 0 < a) {h : ℝ → ℝ} (hh : Measurable h)
    (hu : ∀ t, h t ∈ Set.Icc 0 1) (x : ℝ) : pastAverage a h x ∈ Set.Icc 0 1 := by
  have h0 := pastAverage_mono ha (h := fun _ => 0) measurable_const hh
    (fun _ => ⟨le_rfl, zero_le_one⟩) hu (fun t => (hu t).1) x
  have h1 := pastAverage_mono ha (j := fun _ => 1) hh measurable_const
    hu (fun _ => ⟨zero_le_one, le_rfl⟩) (fun t => (hu t).2) x
  rw [pastAverage_const ha 0] at h0
  rw [pastAverage_const ha 1] at h1
  exact ⟨h0, h1⟩

private lemma pastAverage_eq_primitive {a : ℝ} (ha : 0 < a) {h : ℝ → ℝ}
    (hh : Measurable h) (hu : ∀ t, h t ∈ Set.Icc 0 1) (x : ℝ) :
    pastAverage a h x = (a * Real.exp (-a * x)) *
      ((∫ t in Set.Iic (0 : ℝ), Real.exp (a * t) * h t) + ∫ t in 0..x, Real.exp (a * t) * h t) := by
  rw [pastAverage, ← intervalIntegral.integral_Iic_sub_Iic
    (integrable_weighted_past ha hh hu 0) (integrable_weighted_past ha hh hu x)]
  ring

private lemma continuous_pastAverage {a : ℝ} (ha : 0 < a) {h : ℝ → ℝ}
    (hh : Measurable h) (hu : ∀ t, h t ∈ Set.Icc 0 1) : Continuous (pastAverage a h) := by
  rw [funext (pastAverage_eq_primitive ha hh hu)]
  have hprim : Continuous (fun x => ∫ t in (0 : ℝ)..x, Real.exp (a * t) * h t) := by
    apply intervalIntegral.continuous_primitive
    intro x y
    apply intervalIntegrable_iff.mpr
    exact (integrable_weighted_past ha hh hu (max x y)).mono_set fun _ ht => ht.2
  fun_prop

private lemma hasDerivAt_pastAverage {a : ℝ} (ha : 0 < a) {h : ℝ → ℝ}
    (hh : Continuous h) (hu : ∀ t, h t ∈ Set.Icc 0 1) (x : ℝ) :
    HasDerivAt (pastAverage a h) (a * (h x - pastAverage a h x)) x := by
  have hc : Continuous (fun t : ℝ => Real.exp (a * t) * h t) := by fun_prop
  have hprim := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hderiv := (((hasDerivAt_const_mul (x := x) (-a)).exp).const_mul a).mul
    (hprim.const_add (∫ t in Set.Iic (0 : ℝ), Real.exp (a * t) * h t))
  rw [funext (pastAverage_eq_primitive ha hh.measurable hu)]
  convert hderiv using 1
  have he : Real.exp (-a * x) * Real.exp (a * x) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  linear_combination a * h x * he.symm

private lemma tendsto_pastAverage {a : ℝ} (ha : 0 < a)
    {f : ℕ → ℝ → ℝ} {h : ℝ → ℝ} (hf : ∀ n, Measurable (f n))
    (hu : ∀ n t, f n t ∈ Set.Icc 0 1)
    (hlim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (h x))) (x : ℝ) :
    Tendsto (fun n => pastAverage a (f n) x) atTop (𝓝 (pastAverage a h x)) := by
  have h : Tendsto (fun n => ∫ t in Set.Iic x, Real.exp (a * t) * f n t) atTop
      (𝓝 (∫ t in Set.Iic x, Real.exp (a * t) * h t)) := by
    refine tendsto_integral_of_dominated_convergence (fun t => Real.exp (a * t))
      (fun n => (integrable_weighted_past ha (hf n) (hu n) x).aestronglyMeasurable)
      (integrableOn_exp_mul_Iic ha x) (fun n => ae_of_all _ fun t => ?_)
      (ae_of_all _ fun t => (hlim t).const_mul _)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hu n t).1)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (hu n t).2
  exact h.const_mul _

private noncomputable def average (r s : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  pastAverage r (fun t => pastAverage s h (-t)) (-x)

private lemma continuous_average {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {h : ℝ → ℝ}
    (hh : Measurable h) (hu : ∀ t, h t ∈ Set.Icc 0 1) : Continuous (average r s h) :=
  (continuous_pastAverage hr ((continuous_pastAverage hs hh hu).comp continuous_neg).measurable
    (fun t => pastAverage_unit hs hh hu (-t))).comp continuous_neg

private lemma average_unit {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {h : ℝ → ℝ}
    (hh : Measurable h) (hu : ∀ t, h t ∈ Set.Icc 0 1) (x : ℝ) :
    average r s h x ∈ Set.Icc 0 1 :=
  pastAverage_unit hr ((continuous_pastAverage hs hh hu).comp continuous_neg).measurable
    (fun t => pastAverage_unit hs hh hu (-t)) (-x)

private lemma average_mono {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {h j : ℝ → ℝ}
    (hh : Measurable h) (hj : Measurable j) (hu : ∀ t, h t ∈ Set.Icc 0 1)
    (ju : ∀ t, j t ∈ Set.Icc 0 1) (hle : h ≤ j) : average r s h ≤ average r s j :=
  fun x => pastAverage_mono hr
    ((continuous_pastAverage hs hh hu).comp continuous_neg).measurable
    ((continuous_pastAverage hs hj ju).comp continuous_neg).measurable
    (fun t => pastAverage_unit hs hh hu (-t)) (fun t => pastAverage_unit hs hj ju (-t))
    (fun t => pastAverage_mono hs hh hj hu ju hle (-t)) (-x)

private lemma tendsto_average {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {f : ℕ → ℝ → ℝ} {h : ℝ → ℝ} (hf : ∀ n, Measurable (f n))
    (hu : ∀ n t, f n t ∈ Set.Icc 0 1)
    (hlim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (h x))) (x : ℝ) :
    Tendsto (fun n => average r s (f n) x) atTop (𝓝 (average r s h x)) :=
  tendsto_pastAverage hr
    (fun n => ((continuous_pastAverage hs (hf n) (hu n)).comp continuous_neg).measurable)
    (fun n t => pastAverage_unit hs (hf n) (hu n) (-t))
    (fun t => tendsto_pastAverage hs hf hu hlim (-t)) (-x)

private lemma average_equation {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {h : ℝ → ℝ}
    (hh : Continuous h) (hu : ∀ t, h t ∈ Set.Icc 0 1) :
    ContDiff ℝ 2 (average r s h) ∧ ∀ x, -(s - r) * deriv (average r s h) x -
      deriv (deriv (average r s h)) x + r * s * average r s h x = r * s * h x := by
  let u := average r s h
  let v := pastAverage s h
  have hvc : Continuous v := continuous_pastAverage hs hh.measurable hu
  have huc : Continuous u := continuous_average hr hs hh.measurable hu
  have hv (t : ℝ) : HasDerivAt v (s * (h t - v t)) t := hasDerivAt_pastAverage hs hh hu t
  have hu' (t : ℝ) : HasDerivAt u (r * (u t - v t)) t := by
    have hd : HasDerivAt (pastAverage r (fun y => v (-y))) (r * (v t - u t)) (-t) := by
      simpa only [Function.comp_def, neg_neg, u, average] using
        hasDerivAt_pastAverage hr (hvc.comp continuous_neg)
          (fun x => pastAverage_unit hs hh.measurable hu (-x)) (-t)
    have heq : r * (u t - v t) = (r * (v t - u t)) * (-1) := by ring
    rw [heq]
    change HasDerivAt (pastAverage r (fun y => v (-y)) ∘ fun y => -y) _ t
    exact hd.comp t (hasDerivAt_neg t)
  have he : deriv u = fun t => r * (u t - v t) := funext fun t => (hu' t).deriv
  have hu'' (t : ℝ) :
      HasDerivAt (deriv u) (r * (r * (u t - v t) - s * (h t - v t))) t := by
    rw [he]
    exact ((hu' t).sub (hv t)).const_mul r
  refine ⟨?_, fun t => ?_⟩
  · change ContDiff ℝ (1 + 1) u
    rw [contDiff_succ_iff_deriv, contDiff_one_iff_deriv]
    refine ⟨fun t => (hu' t).differentiableAt, by simp, fun t => (hu'' t).differentiableAt, ?_⟩
    rw [funext fun t => (hu'' t).deriv]
    fun_prop
  · change -(s - r) * deriv u t - deriv (deriv u) t + r * s * u t = r * s * h t
    rw [(hu' t).deriv, (hu'' t).deriv]
    ring

private lemma linear_nonpos_of_bounded {u : ℝ → ℝ} {r s B : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hu : ContDiff ℝ 1 u) (hB : ∀ t, u t ≤ B)
    {S : Set ℝ} (hS : S.Finite) (hu₂ : ∀ x ∉ S, DifferentiableAt ℝ (deriv u) x)
    (hineq : ∀ x ∉ S, 0 ≤ deriv (deriv u) x + (s - r) * deriv u x - r * s * u x) :
    ∀ x, u x ≤ 0 := by
  intro z
  by_contra! hz
  let ε := u z / 4
  have hε : 0 < ε := by dsimp [ε]; positivity
  let W (x : ℝ) := ε * (Real.exp (r * (x - z)) + Real.exp (-s * (x - z)))
  have hW : ContDiff ℝ 2 W := by dsimp [W]; fun_prop
  have hd₀ (x : ℝ) : HasDerivAt (fun t => Real.exp (r * (t - z)))
      (r * Real.exp (r * (x - z))) x := by
    simpa only [id_eq, mul_one, mul_comm] using (((hasDerivAt_id x).sub_const z).const_mul r).exp
  have hd₁ (x : ℝ) : HasDerivAt (fun t => Real.exp (-s * (t - z)))
      (-s * Real.exp (-s * (x - z))) x := by
    simpa only [id_eq, mul_one, mul_comm] using (((hasDerivAt_id x).sub_const z).const_mul (-s)).exp
  have hd (x : ℝ) : HasDerivAt W
      (ε * (r * Real.exp (r * (x - z)) + -s * Real.exp (-s * (x - z)))) x :=
    ((hd₀ x).add (hd₁ x)).const_mul ε
  have he (x : ℝ) :
      deriv (deriv W) x + (s - r) * deriv W x - r * s * W x = 0 := by
    have hdd : HasDerivAt (fun t => ε * (r * Real.exp (r * (t - z)) +
          -s * Real.exp (-s * (t - z))))
        (ε * (r * (r * Real.exp (r * (x - z))) + -s * (-s * Real.exp (-s * (x - z))))) x :=
      (((hd₀ x).const_mul r).add ((hd₁ x).const_mul (-s))).const_mul ε
    rw [funext fun t => (hd t).deriv, hdd.deriv]
    dsimp [W]
    ring
  have hBtop : Tendsto (fun x => ε * Real.exp (r * (x - z))) atTop atTop :=
    (Real.tendsto_exp_atTop.comp ((tendsto_atTop_add_const_right _ (-z)
      tendsto_id).const_mul_atTop hr)).const_mul_atTop hε
  have hBbot : Tendsto (fun x => ε * Real.exp (-s * (x - z))) atBot atTop :=
    (Real.tendsto_exp_atTop.comp ((tendsto_atBot_add_const_right _ (-z)
      tendsto_id).const_mul_atBot_of_neg (neg_neg_of_pos hs))).const_mul_atTop hε
  have hWtop : Tendsto W atTop atTop := tendsto_atTop_mono (fun x => by
    dsimp [W]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_pos _).le) hε.le) hBtop
  have hWbot : Tendsto W atBot atTop := tendsto_atTop_mono (fun x => by
    dsimp [W]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.exp_pos _).le) hε.le) hBbot
  have htail {F : Filter ℝ} (h : Tendsto W F atTop) (b : ℝ) (hb : 0 < b) :
      ∀ᶠ x in F, (u - W) x < b := by
    filter_upwards [(tendsto_atTop.1 h) B] with x hx
    change u x - W x < b
    linarith [hB x]
  have hdiff (x : ℝ) : deriv (u - W) x = deriv u x - deriv W x :=
    deriv_sub (hu.differentiable one_ne_zero x) (hW.differentiable two_ne_zero x)
  have hup (x : ℝ) (hx : x ∉ S) :
      0 ≤ deriv (deriv (u - W)) x + (s - r) * deriv (u - W) x - r * s * (u - W) x := by
    rw [funext hdiff, deriv_fun_sub]
    · change 0 ≤ _ + _ - r * s * (u x - W x)
      linarith [hineq x hx, he x]
    · exact hu₂ x hx
    · exact hW.differentiable_deriv_two x
  have hzW := linear_nonpos (mul_pos hr hs) (hu.sub (hW.of_le (by decide)))
    (htail hWbot) (htail hWtop) hS hup z
  change u z - W z ≤ 0 at hzW
  simp [W, ε] at hzW
  linarith

private lemma reaction_antitone {g : ℝ → ℝ → ℝ} {α μ μs : ℝ}
    (hg : IsSterileMaleReaction g α μ μs) {f : ℝ} (hf : f ∈ Set.Icc 0 1) :
    AntitoneOn (g f) (Set.Ici 0) := by
  rcases hf.1.eq_or_lt with h0 | h0
  · subst f
    exact fun _ h₁ _ h₂ _ => (hg.zero_female_density _ h₂).le.trans_eq
      (hg.zero_female_density _ h₁).symm
  have hcont : ContinuousOn (g f) (Set.Ici 0) :=
    hg.smooth.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ t => ⟨hf, t⟩)
  apply StrictAntiOn.antitoneOn
  apply strictAntiOn_of_deriv_neg (convex_Ici 0) hcont
  intro t ht
  rw [interior_Ici] at ht
  rw [← derivWithin_of_mem_nhds (Ici_mem_nhds ht)]
  exact hg.reproduction_decreases f ⟨h0, hf.2⟩ t ht.le

private lemma exists_monotone_reaction_step {g : ℝ → ℝ → ℝ} {α μ μs B : ℝ}
    (hg : IsSterileMaleReaction g α μ μs) :
    ∃ k > 0, ∀ m ∈ Set.Icc 0 B,
      MonotoneOn (fun f => f + g f m / k) (Set.Icc 0 1) ∧
        ∀ f ∈ Set.Icc 0 1, f + g f m / k ∈ Set.Icc 0 1 := by
  let S := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc 0 B
  obtain ⟨K, hK⟩ := (hg.smooth.mono (t := S) (fun _ h => ⟨h.1, h.2.1⟩)).exists_lipschitzOnWith
    one_ne_zero ((convex_Icc 0 1).prod (convex_Icc 0 B)) (isCompact_Icc.prod isCompact_Icc)
  let k : ℝ := (K : ℝ) + 1
  have hk : 0 < k := by dsimp [k]; positivity
  refine ⟨k, hk, fun m hm => ?_⟩
  have hmono : MonotoneOn (fun f => f + g f m / k) (Set.Icc 0 1) := by
    intro f hf f' hf' hle
    have hdist := hK.dist_le_mul (x := (f, m)) (y := (f', m)) ⟨hf, hm⟩ ⟨hf', hm⟩
    change dist (g f m) (g f' m) ≤ (K : ℝ) * dist (f, m) (f', m) at hdist
    have he : dist ((f, m) : ℝ × ℝ) (f', m) = f' - f := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
        abs_of_nonpos (sub_nonpos.mpr hle)]
      ring
    rw [Real.dist_eq, he] at hdist
    have hbound := (le_abs_self (g f m - g f' m)).trans hdist
    have hkle : (K : ℝ) ≤ k := by dsimp [k]; linarith
    have hKle := mul_le_mul_of_nonneg_right hkle (sub_nonneg.mpr hle)
    have hq : (g f m - g f' m) / k ≤ f' - f :=
      (div_le_iff₀ hk).2 (by simpa only [mul_comm k] using hbound.trans hKle)
    dsimp only
    rw [sub_div] at hq
    linarith
  refine ⟨hmono, fun f hf => ⟨?_, ?_⟩⟩
  · simpa [hg.zero_female_density m hm.1] using
      hmono ⟨le_rfl, zero_le_one⟩ hf hf.1
  · have hneg : g 1 m ≤ 0 := (reaction_antitone hg ⟨zero_le_one, le_rfl⟩
      (Set.mem_Ici.mpr le_rfl) hm.1 hm.1).trans_eq hg.root_one
    have hle := hmono hf ⟨zero_le_one, le_rfl⟩ hf.2
    exact hle.trans (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hneg hk.le))

private lemma compare_average {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {H u : ℝ → ℝ}
    (hH : Continuous H) (hHu : ∀ x, H x ∈ Set.Icc 0 1)
    (hu : ContDiff ℝ 1 u) (huu : ∀ x, u x ∈ Set.Icc 0 1)
    {S : Set ℝ} (hS : S.Finite) (hu₂ : ∀ x ∉ S, DifferentiableAt ℝ (deriv u) x) :
    (∀ x ∉ S, -(s - r) * deriv u x - deriv (deriv u) x + r * s * u x ≤ r * s * H x) →
      u ≤ average r s H := by
  intro hsub
  let v := average r s H
  obtain ⟨hv, heq⟩ := average_equation hr hs hH hHu
  have hdiff (x : ℝ) : deriv (u - v) x = deriv u x - deriv v x :=
    deriv_sub (hu.differentiable one_ne_zero x) (hv.differentiable two_ne_zero x)
  have hdiff₂ (x : ℝ) (hx : x ∉ S) :
      HasDerivAt (deriv (u - v)) (deriv (deriv u) x - deriv (deriv v) x) x := by
    rw [funext hdiff]
    exact (hu₂ x hx).hasDerivAt.sub (hv.differentiable_deriv_two x).hasDerivAt
  have hb (x : ℝ) : (u - v) x ≤ 1 :=
    sub_le_self _ (average_unit hr hs hH.measurable hHu x).1 |>.trans (huu x).2
  refine fun x => sub_nonpos.1 (linear_nonpos_of_bounded hr hs
    (hu.sub (hv.of_le (by decide))) hb hS (fun x hx => (hdiff₂ x hx).differentiableAt) ?_ x)
  intro t ht
  change 0 ≤ deriv (deriv (u - v)) t + (s - r) * deriv (u - v) t - r * s * (u t - v t)
  rw [hdiff t, (hdiff₂ t ht).deriv]
  linarith [hsub t ht, heq t]

private lemma average_le_of_supersolution {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {H u : ℝ → ℝ}
    (hH : Continuous H) (hHu : ∀ x, H x ∈ Set.Icc 0 1)
    (hu : ContDiff ℝ 1 u) (huu : ∀ x, u x ∈ Set.Icc 0 1)
    {S : Set ℝ} (hS : S.Finite) (hu₂ : ∀ x ∉ S, DifferentiableAt ℝ (deriv u) x)
    (hsup : ∀ x ∉ S, r * s * H x ≤ -(s - r) * deriv u x - deriv (deriv u) x + r * s * u x) :
    average r s H ≤ u := by
  let v := average r s H
  obtain ⟨hv, heq⟩ := average_equation hr hs hH hHu
  have hdiff (x : ℝ) : deriv (v - u) x = deriv v x - deriv u x :=
    deriv_sub (hv.differentiable two_ne_zero x) (hu.differentiable one_ne_zero x)
  have hdiff₂ (x : ℝ) (hx : x ∉ S) :
      HasDerivAt (deriv (v - u)) (deriv (deriv v) x - deriv (deriv u) x) x := by
    rw [funext hdiff]
    exact (hv.differentiable_deriv_two x).hasDerivAt.sub (hu₂ x hx).hasDerivAt
  have hb (x : ℝ) : (v - u) x ≤ 1 :=
    sub_le_self _ (huu x).1 |>.trans (average_unit hr hs hH.measurable hHu x).2
  refine fun x => sub_nonpos.1 (linear_nonpos_of_bounded hr hs
    ((hv.of_le (by decide)).sub hu) hb hS (fun x hx => (hdiff₂ x hx).differentiableAt) ?_ x)
  intro t ht
  change 0 ≤ deriv (deriv (v - u)) t + (s - r) * deriv (v - u) t - r * s * (v t - u t)
  rw [hdiff t, (hdiff₂ t ht).deriv]
  linarith [hsup t ht, heq t]

private lemma exists_profile_below {g : ℝ → ℝ → ℝ} {α μ μs c B : ℝ}
    (hg : IsSterileMaleReaction g α μ μs) {m u : ℝ → ℝ}
    (hm : Continuous m) (hmB : ∀ x, m x ∈ Set.Icc 0 B)
    (hu : ContDiff ℝ 1 u) (huu : ∀ x, u x ∈ Set.Icc 0 1)
    {S : Set ℝ} (hS : S.Finite) (hu₂ : ∀ x ∉ S, DifferentiableAt ℝ (deriv u) x)
    (hsup : ∀ x ∉ S, g (u x) (m x) ≤ -c * deriv u x - deriv (deriv u) x) :
    ∃ f, ContDiff ℝ 2 f ∧ (∀ x, f x ∈ Set.Icc 0 1) ∧ f ≤ u ∧
      (∀ x, -c * deriv f x - deriv (deriv f) x = g (f x) (m x)) ∧
      ∀ l : ℝ → ℝ, ContDiff ℝ 1 l → (∀ x, l x ∈ Set.Icc 0 1) → l ≤ u →
        ∀ T : Set ℝ, T.Finite → (∀ x ∉ T, DifferentiableAt ℝ (deriv l) x) →
          (∀ x ∉ T, -c * deriv l x - deriv (deriv l) x ≤ g (l x) (m x)) → l ≤ f := by
  obtain ⟨k, hk, hK⟩ := exists_monotone_reaction_step (B := B) hg
  obtain ⟨r, s, hr, hs, hc, hrs, _⟩ := exists_carpet_roots c hk
  let H (v : ℝ → ℝ) (x : ℝ) := v x + g (v x) (m x) / k
  have hHunit {v : ℝ → ℝ} (hv : ∀ x, v x ∈ Set.Icc 0 1) (x : ℝ) :
      H v x ∈ Set.Icc 0 1 := (hK (m x) (hmB x)).2 (v x) (hv x)
  have hHmon {v w : ℝ → ℝ} (hv : ∀ x, v x ∈ Set.Icc 0 1)
      (hw : ∀ x, w x ∈ Set.Icc 0 1) (hle : v ≤ w) : H v ≤ H w :=
    fun x => (hK (m x) (hmB x)).1 (hv x) (hw x) (hle x)
  have hcont : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 B) :=
    hg.smooth.continuousOn.mono (fun _ h => ⟨h.1, h.2.1⟩)
  have hmapp {v : ℝ → ℝ} (hv : ∀ x, v x ∈ Set.Icc 0 1) :
      Set.MapsTo (fun x => (v x, m x)) Set.univ (Set.Icc 0 1 ×ˢ Set.Icc 0 B) :=
    fun x _ => ⟨hv x, hmB x⟩
  have hHc {v : ℝ → ℝ} (hc : Continuous v) (hv : ∀ x, v x ∈ Set.Icc 0 1) :
      Continuous (H v) := by
    have h := continuousOn_univ.1 (hcont.comp (hc.prodMk hm).continuousOn (hmapp hv))
    exact hc.add (h.div_const k)
  have hHm {v : ℝ → ℝ} (hv : Measurable v) (hvu : ∀ x, v x ∈ Set.Icc 0 1) :
      Measurable (H v) := by
    have hmp : Measurable (fun x => (v x, m x)) := hv.prodMk hm.measurable
    have h := (continuousOn_iff_continuous_domRestrict.mp hcont).measurable.comp
      (hmp.subtype_mk (h := fun x => hmapp hvu (Set.mem_univ x)))
    exact hv.add (h.div_const k)
  let P (v : ℝ → ℝ) := average r s (H v)
  let seq : ℕ → ℝ → ℝ := Nat.rec u (fun _ v => P v)
  have hdata (n : ℕ) : Continuous (seq n) ∧ ∀ x, seq n x ∈ Set.Icc 0 1 := by
    induction n with
    | zero => exact ⟨hu.continuous, huu⟩
    | succ n ih =>
      have hm := (hHc ih.1 ih.2).measurable
      exact ⟨continuous_average hr hs hm (hHunit ih.2), average_unit hr hs hm (hHunit ih.2)⟩
  have hPmono {v w : ℝ → ℝ} (hv : Continuous v) (hvu : ∀ x, v x ∈ Set.Icc 0 1)
      (hw : Continuous w) (hwu : ∀ x, w x ∈ Set.Icc 0 1) (hle : v ≤ w) : P v ≤ P w :=
    average_mono hr hs (hHc hv hvu).measurable (hHc hw hwu).measurable
      (hHunit hvu) (hHunit hwu) (hHmon hvu hwu hle)
  have hineq (v : ℝ → ℝ) (x : ℝ) : r * s * H v x = k * v x + g (v x) (m x) := by
    rw [hrs]
    dsimp [H]
    field_simp
  have hanti : Antitone seq := by
    apply antitone_nat_of_succ_le
    intro n
    induction n with
    | zero =>
      apply average_le_of_supersolution hr hs (hHc hu.continuous huu) (hHunit huu) hu huu hS hu₂
      intro x hx
      rw [hineq, hc, hrs]
      linarith [hsup x hx]
    | succ n ih => exact hPmono (hdata (n + 1)).1 (hdata (n + 1)).2 (hdata n).1 (hdata n).2 ih
  let f (x : ℝ) := ⨅ n, seq n x
  have hbelow (x : ℝ) : BddBelow (Set.range (fun n => seq n x)) :=
    ⟨0, fun y ⟨n, hn⟩ => by simpa only [← hn] using (hdata n).2 x |>.1⟩
  have hlim (x : ℝ) : Tendsto (fun n => seq n x) atTop (𝓝 (f x)) :=
    tendsto_atTop_ciInf (fun _ _ h => hanti h x) (hbelow x)
  have hlower (x : ℝ) : 0 ≤ f x := le_ciInf fun n => (hdata n).2 x |>.1
  have hfu (x : ℝ) : f x ≤ u x := ciInf_le (hbelow x) 0
  have hfr (x : ℝ) : f x ∈ Set.Icc 0 1 := ⟨hlower x, (hfu x).trans (huu x).2⟩
  have hfm : Measurable f := Measurable.iInf fun n => (hdata n).1.measurable
  have hlimH (x : ℝ) : Tendsto (fun n => H (seq n) x) atTop (𝓝 (H f x)) := by
    have hd := hcont (f x, m x) ⟨hfr x, hmB x⟩
    have ht : Tendsto (fun n => (seq n x, m x)) atTop
        (𝓝[Set.Icc 0 1 ×ˢ Set.Icc 0 B] (f x, m x)) :=
      tendsto_nhdsWithin_iff.2
        ⟨(hlim x).prodMk_nhds tendsto_const_nhds,
          .of_forall fun n => ⟨(hdata n).2 x, hmB x⟩⟩
    exact (hlim x).add ((hd.tendsto.comp ht).div_const k)
  have hfix : f = P f := by
    funext x
    exact tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 (hlim x))
      (tendsto_average hr hs (fun n => (hHc (hdata n).1 (hdata n).2).measurable)
        (fun n => hHunit (hdata n).2) hlimH x)
  have hfc : Continuous f := hfix ▸ continuous_average hr hs (hHm hfm hfr) (hHunit hfr)
  obtain ⟨hf₂, hfode⟩ := average_equation hr hs (hHc hfc hfr) (hHunit hfr)
  change ContDiff ℝ 2 (P f) at hf₂
  have hode (x : ℝ) : -c * deriv f x - deriv (deriv f) x = g (f x) (m x) := by
    have he : -(s - r) * deriv (P f) x - deriv (deriv (P f)) x + r * s * P f x = r * s * H f x :=
      hfode x
    rw [← hfix, hineq, hc, hrs] at he
    linarith
  refine ⟨f, hfix ▸ hf₂, hfr, hfu, hode, ?_⟩
  intro l hl hlu hluu T hT hl₂ hsub
  have hstep : l ≤ P l := by
    apply compare_average hr hs (hHc hl.continuous hlu) (hHunit hlu) hl hlu hT hl₂
    intro x hx
    rw [hineq, hc, hrs]
    linarith [hsub x hx]
  have hall (n : ℕ) : l ≤ seq n := by
    induction n with
    | zero => exact hluu
    | succ n ih => exact hstep.trans (hPmono hl.continuous hlu (hdata n).1 (hdata n).2 ih)
  exact fun x => le_ciInf fun n => hall n x

private noncomputable def joinAt (a : ℝ) (f g : ℝ → ℝ) : ℝ → ℝ :=
  (Set.Iic a).piecewise f g

private lemma joinAt_eventually_left {a x : ℝ} {f g : ℝ → ℝ} (h : x < a) :
    joinAt a f g =ᶠ[𝓝 x] f := by
  filter_upwards [eventually_lt_nhds h] with y hy
  exact Set.piecewise_eq_of_mem _ _ _ hy.le

private lemma joinAt_eventually_right {a x : ℝ} {f g : ℝ → ℝ} (h : a < x) :
    joinAt a f g =ᶠ[𝓝 x] g := by
  filter_upwards [eventually_gt_nhds h] with y hy
  exact Set.piecewise_eq_of_notMem _ _ _ hy.not_ge

private lemma contDiff_joinAt {a : ℝ} {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (h₀ : f a = g a) (h₁ : deriv f a = deriv g a) :
    ContDiff ℝ 1 (joinAt a f g) := by
  have hfd := hf.differentiable one_ne_zero
  have hgd := hg.differentiable one_ne_zero
  have hd (x : ℝ) : HasDerivAt (joinAt a f g) (joinAt a (deriv f) (deriv g) x) x := by
    rcases lt_trichotomy x a with h | rfl | h
    · have he : joinAt a f g =ᶠ[𝓝 x] f := joinAt_eventually_left h
      have hp : joinAt a (deriv f) (deriv g) x = deriv f x :=
        Set.piecewise_eq_of_mem _ _ _ h.le
      rw [hp]
      exact (hfd x).hasDerivAt.congr_of_eventuallyEq he
    · have ha : joinAt x (deriv f) (deriv g) x = deriv f x := by simp [joinAt]
      rw [ha]
      have hL : HasDerivWithinAt (joinAt x f g) (deriv f x) (Set.Iic x) x :=
        (hfd x).hasDerivAt.hasDerivWithinAt.congr_of_mem
          (fun y hy => Set.piecewise_eq_of_mem _ _ _ hy) le_rfl
      have hR : HasDerivWithinAt (joinAt x f g) (deriv f x) (Set.Ici x) x := by
        rw [h₁]
        apply (hgd x).hasDerivAt.hasDerivWithinAt.congr_of_mem _ le_rfl
        intro y hy
        rcases hy.eq_or_lt with he | hlt
        · subst y
          simpa [joinAt] using h₀
        · exact Set.piecewise_eq_of_notMem _ _ _ hlt.not_ge
      exact (hL.union hR).hasDerivAt (by simp)
    · have he : joinAt a f g =ᶠ[𝓝 x] g := joinAt_eventually_right h
      have hp : joinAt a (deriv f) (deriv g) x = deriv g x :=
        Set.piecewise_eq_of_notMem _ _ _ h.not_ge
      rw [hp]
      exact (hgd x).hasDerivAt.congr_of_eventuallyEq he
  rw [contDiff_one_iff_deriv, funext fun x => (hd x).deriv]
  refine ⟨fun x => (hd x).differentiableAt, ?_⟩
  exact Continuous.piecewise
    (fun x hx => (Set.mem_singleton_iff.1 (frontier_Iic_subset a hx)) ▸ h₁)
    (contDiff_one_iff_deriv.1 hf).2 (contDiff_one_iff_deriv.1 hg).2

private lemma conservative_profile {q Q : ℝ → ℝ} {K : NNReal}
    (hlip : LipschitzWith K q) (hQ : ∀ x, HasDerivAt Q (q x) x) (b : ℝ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ f 0 = b ∧ deriv f 0 = 0 ∧
      (∀ t, deriv (deriv f) t = -q (f t)) ∧
      ∀ t, (deriv f t) ^ 2 / 2 + Q (f t) = Q b := by
  let A (x : ℝ × ℝ) := (x.2, -q x.1)
  have hq : LipschitzWith (K * 1) (q ∘ (Prod.fst : ℝ × ℝ → ℝ)) :=
    hlip.comp LipschitzWith.prod_fst
  have hq' : LipschitzWith K (-(fun x : ℝ × ℝ => q x.1)) := by
    simpa only [mul_one, Function.comp_def] using hq.neg
  have hL : LipschitzWith (max 1 K) A := LipschitzWith.prodMk LipschitzWith.prod_snd hq'
  have hA : Continuous (Function.uncurry (fun (_ : ℝ) => A)) := by
    change Continuous (A ∘ (Prod.snd : ℝ × (ℝ × ℝ) → ℝ × ℝ))
    exact hL.continuous.comp continuous_snd
  obtain ⟨u, ⟨hu₀, hu⟩, _⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
      (fun _ => A) 0 (b, 0) (max 1 K) hA (fun _ => hL)
  let f (x : ℝ) := (u x).1
  let v (x : ℝ) := (u x).2
  have h₀ : f 0 = b := congrArg Prod.fst hu₀
  have hv₀ : v 0 = 0 := congrArg Prod.snd hu₀
  have hfd (t : ℝ) : HasDerivAt f (v t) t := (hu t).fst
  have hvd (t : ℝ) : HasDerivAt v (-q (f t)) t := (hu t).snd
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hfd x).continuousAt
  have hf' : deriv f = v := funext fun x => (hfd x).deriv
  have hv' : deriv v = fun t => -q (f t) := funext fun x => (hvd x).deriv
  have hf₂ : ContDiff ℝ 2 f := by
    change ContDiff ℝ (1 + 1) f
    rw [contDiff_succ_iff_deriv, contDiff_one_iff_deriv, hf', hv']
    exact ⟨fun x => (hfd x).differentiableAt, by simp, fun x => (hvd x).differentiableAt,
      (hlip.continuous.comp hfc).neg⟩
  let E (t : ℝ) := v t ^ 2 / 2 + Q (f t)
  have hE (t : ℝ) : HasDerivAt E 0 t := by
    have hE' : HasDerivAt E _ t :=
      (((hvd t).pow 2).div_const 2).add ((hQ (f t)).comp t (hfd t))
    convert hE' using 1
    ring
  have hval (t : ℝ) : E t = Q b := by
    rw [is_const_of_deriv_eq_zero (fun x => (hE x).differentiableAt)
      (fun x => (hE x).deriv) t 0]
    simp [E, h₀, hv₀]
  exact ⟨f, hf₂, h₀, hf' ▸ hv₀, fun x => by simp [hf', hv'], fun x => by
    simpa only [E, hf'] using hval x⟩

private lemma conservative_descent {q Q : ℝ → ℝ} {f : ℝ → ℝ} {b e : ℝ}
    (he : 0 < e) (heb : e < b) (hqb : 0 < q b) (hQ : Continuous Q)
    (hpeak : ∀ z ∈ Set.Ico 0 b, Q z < Q b)
    (hf : ContDiff ℝ 2 f) (hf₀ : f 0 = b) (hv₀ : deriv f 0 = 0)
    (hf'' : ∀ t, deriv (deriv f) t = -q (f t))
    (hE : ∀ t, (deriv f t) ^ 2 / 2 + Q (f t) = Q b) :
    ∃ T > 0, f T = e ∧
      (∀ t ∈ Set.Icc 0 T, f t ∈ Set.Icc e b) ∧
      ∀ t ∈ Set.Ioc 0 T, deriv f t < 0 := by
  let v := deriv f
  have hvc : Continuous v := (hf.deriv' (n := 1)).continuous
  have hdc : Continuous (deriv v) := (contDiff_one_iff_deriv.1 (hf.deriv' (n := 1))).2
  have hneg : deriv v 0 < 0 := by rw [hf'' 0, hf₀]; linarith
  obtain ⟨z, hz, hzineq⟩ := exists_right_interval
    ((eventually_lt_const hdc hneg).and
      (eventually_const_lt hf.continuous (x := 0) (hf₀.symm ▸ heb)))
  have hzv (t : ℝ) (ht : t ∈ Set.Ioc 0 z) : v t < 0 := by
    have hanti : StrictAntiOn v (Set.Icc 0 z) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc 0 z) hvc.continuousOn
      intro u hu
      rw [interior_Icc] at hu
      exact (hzineq u ⟨hu.1.le, hu.2.le⟩).1
    exact (hanti ⟨le_rfl, hz.le⟩ ⟨ht.1.le, ht.2⟩ ht.1).trans_eq hv₀
  let S := {t | z ≤ t ∧ (f t ≤ e ∨ 0 ≤ v t)}
  have hclosed : IsClosed S := isClosed_Ici.inter
    ((isClosed_Iic.preimage hf.continuous).union (isClosed_Ici.preimage hvc))
  have hbound : BddBelow S := ⟨z, fun _ hx => hx.1⟩
  have hbefore {t : ℝ} (ht : t ∉ S) (hbnd : z ≤ t) : e < f t ∧ v t < 0 := by
    change ¬ (z ≤ t ∧ (f t ≤ e ∨ 0 ≤ v t)) at ht
    push Not at ht
    exact ht hbnd
  have hne : S.Nonempty := by
    by_contra hempty
    have hempty (x : ℝ) : x ∉ S := fun hx => hempty ⟨x, hx⟩
    have hprev (t : ℝ) (ht : 0 < t) : v t < 0 := by
      rcases le_or_gt t z with htz | hzt
      · exact hzv t ⟨ht, htz⟩
      · exact (hbefore (hempty t) hzt.le).2
    have ha : StrictAntiOn f (Set.Ici 0) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici 0) hf.continuous.continuousOn
      rwa [interior_Ici]
    have hfzb := (ha (by simp) hz.le hz).trans_eq hf₀
    obtain ⟨j, hj, hmax⟩ := isCompact_Icc.exists_isMaxOn
      ⟨f z, (hzineq z ⟨hz.le, le_rfl⟩).2.le, le_rfl⟩ hQ.continuousOn
    have hgap := hpeak j ⟨he.le.trans hj.1, hj.2.trans_lt hfzb⟩
    let δ := Real.sqrt (2 * (Q b - Q j))
    have hδ : 0 < δ := Real.sqrt_pos.2 (by linarith)
    have hδ₂ : δ ^ 2 = 2 * (Q b - Q j) := Real.sq_sqrt (by linarith)
    have hvbound (t : ℝ) (ht : z ≤ t) : v t ≤ -δ := by
      have hvn := (hbefore (hempty t) ht).2
      have hi : f t ∈ Set.Icc e (f z) := ⟨(hbefore (hempty t) ht).1.le,
        ha.antitoneOn hz.le (hz.le.trans ht) ht⟩
      have hQle := hmax hi
      by_contra! hpos
      have hs : (-v t) ^ 2 < δ ^ 2 :=
        pow_lt_pow_left₀ (by linarith) (neg_nonneg.mpr hvn.le) (by decide)
      have hEt : v t ^ 2 / 2 + Q (f t) = Q b := hE t
      change Q (f t) ≤ Q j at hQle
      rw [neg_sq] at hs
      linarith only [hEt, hQle, hs, hδ₂]
    let F (t : ℝ) := f t + δ * (t - z)
    have hF : AntitoneOn F (Set.Ici z) := by
      have hder (t : ℝ) : HasDerivAt F (deriv f t + δ) t := by
        change HasDerivAt (f + fun t => δ * (t - z)) _ t
        simpa only [mul_one, id_eq] using
          ((hf.differentiable two_ne_zero t).hasDerivAt.add
            (((hasDerivAt_id t).sub_const z).const_mul δ))
      have hd : Differentiable ℝ F := fun t => (hder t).differentiableAt
      apply antitoneOn_of_deriv_nonpos (convex_Ici z) hd.continuous.continuousOn hd.differentiableOn
      intro t ht
      rw [interior_Ici] at ht
      rw [(hder t).deriv]
      have hb : deriv f t ≤ -δ := hvbound t ht.le
      linarith
    let w := z + (b + 1) / δ
    have hw : z ≤ w := le_add_of_nonneg_right (div_nonneg (by linarith) hδ.le)
    have h := hF (by simp) hw hw
    have hcalc : δ * (w - z) = b + 1 := by dsimp [w]; field_simp; ring
    dsimp [F] at h
    rw [hcalc, sub_self, mul_zero, add_zero] at h
    linarith [(hbefore (hempty w) hw).1]
  let T := sInf S
  have hT : T ∈ S := hclosed.csInf_mem hne hbound
  have hzS : z ∉ S := by
    intro h
    exact h.2.elim (hzineq z ⟨hz.le, le_rfl⟩).2.not_ge (hzv z ⟨hz, le_rfl⟩).not_ge
  have hzt : z < T := lt_of_le_of_ne hT.1 fun h => hzS (h.symm ▸ hT)
  have hTpos := hz.trans hzt
  have hprior (t : ℝ) (ht : t ∈ Set.Ioo 0 T) : v t < 0 := by
    rcases le_or_gt t z with htz | hzt'
    · exact hzv t ⟨ht.1, htz⟩
    · exact (hbefore (fun h => ht.2.not_ge (csInf_le hbound h)) hzt'.le).2
  have hmono := strictAntiOn_of_deriv_neg (convex_Icc 0 T) hf.continuous.continuousOn
    (fun t ht => hprior t (by rwa [← interior_Icc]))
  have hfb := (hmono ⟨le_rfl, hTpos.le⟩ ⟨hTpos.le, le_rfl⟩ hTpos).trans_eq hf₀
  have hpre {p : ℝ → Prop} (hp : ∀ᶠ y in 𝓝 T, p y) :
      ∃ t, z < t ∧ t < T ∧ p t := by
    obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hp
    obtain ⟨t, ht₁, ht₂⟩ := exists_between (max_lt hzt hlu.1)
    exact ⟨t, (le_max_left _ _).trans_lt ht₁, ht₂,
      hsub ⟨(le_max_right _ _).trans_lt ht₁, ht₂.trans hlu.2⟩⟩
  have hfe : e ≤ f T := by
    by_contra! h
    obtain ⟨t, htz, htT, hft⟩ := hpre (eventually_lt_const hf.continuous h)
    exact htT.not_ge (csInf_le hbound ⟨htz.le, Or.inl hft.le⟩)
  have hvt : v T ≤ 0 := by
    by_contra! h
    obtain ⟨t, htz, htT, hvt⟩ := hpre (eventually_const_lt hvc h)
    exact htT.not_ge (csInf_le hbound ⟨htz.le, Or.inr hvt.le⟩)
  have hvT : v T < 0 := lt_of_le_of_ne hvt fun hvz => by
    have hh := hE T
    have hq := hpeak (f T) ⟨he.le.trans hfe, hfb⟩
    change v T ^ 2 / 2 + Q (f T) = Q b at hh
    rw [hvz, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, zero_add] at hh
    exact hq.ne hh
  have hfeq : f T = e := (hT.2.resolve_right hvT.not_ge).antisymm hfe
  refine ⟨T, hTpos, hfeq, fun t ht => ?_, fun t ht => ?_⟩
  · exact ⟨hfeq ▸ hmono.antitoneOn ht ⟨hTpos.le, le_rfl⟩ ht.2,
      hf₀ ▸ hmono.antitoneOn ⟨le_rfl, hTpos.le⟩ ht ht.1⟩
  · rcases ht.2.lt_or_eq with h | h
    · exact hprior t ⟨ht.1, h⟩
    · exact h ▸ hvT

private lemma lower_barrier {q Q : ℝ → ℝ} {K : NNReal} {b c : ℝ} (hc : c ≤ 0)
    (hb : 0 < b) (hb₁ : b ≤ 1) (hqb : 0 < q b) (hlip : LipschitzWith K q)
    (hQ : ∀ t, HasDerivAt Q (q t) t) (hpeak : ∀ t ∈ Set.Ico 0 b, Q t < Q b) :
    ∃ w > 0, ∃ l : ℝ → ℝ, ∃ S : Set ℝ, S.Finite ∧ w ∈ S ∧
      ContDiff ℝ 1 l ∧ (∀ t, l t ∈ Set.Icc 0 b) ∧ (∀ t ≤ 0, l t = b) ∧
      (∀ t ≥ w, l t = 0) ∧ (∀ t ∉ S, DifferentiableAt ℝ (deriv l) t) ∧
      ∀ t ∉ S, t < w → -c * deriv l t - deriv (deriv l) t ≤ q (l t) := by
  let C : ℝ := |q 0| + K + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hqC (t : ℝ) (ht : t ∈ Set.Icc 0 1) : -C ≤ q t := by
    have hh := hlip.dist_le_mul t 0
    simp only [Real.dist_eq, sub_zero, abs_of_nonneg ht.1] at hh
    have hh' := (neg_le_abs (q t - q 0)).trans hh
    have hb' := mul_le_of_le_one_right (NNReal.coe_nonneg K) ht.2
    dsimp [C]
    linarith [neg_le_abs (q 0)]
  have hQc : Continuous Q := continuous_iff_continuousAt.mpr fun t => (hQ t).continuousAt
  have haux : Continuous (fun t => Q b - Q t - C * t) := by fun_prop
  have h0 : 0 < Q b - Q 0 - C * 0 := by simpa using sub_pos.mpr (hpeak 0 ⟨le_rfl, hb⟩)
  obtain ⟨z, hz, hpos⟩ := exists_right_interval (eventually_const_lt haux h0)
  obtain ⟨e, he, heb⟩ := exists_between (lt_min hz hb)
  have heqb : e < b := heb.trans_le (min_le_right _ _)
  have heQ : C * e < Q b - Q e := by
    have hh := hpos e ⟨he.le, heb.le.trans (min_le_left _ _)⟩
    exact sub_pos.mp hh
  obtain ⟨f, hf, hf₀, hv₀, hf'', hE⟩ := conservative_profile hlip hQ b
  obtain ⟨T, hT, hfT, hfbounds, hfv⟩ :=
    conservative_descent he heqb hqb hQc hpeak hf hf₀ hv₀ hf'' hE
  let v := deriv f T
  have hv : v < 0 := hfv T ⟨hT, le_rfl⟩
  let a := -v / (2 * e)
  have ha : 0 < a := div_pos (neg_pos.mpr hv) (by positivity)
  have hae : 2 * e * a = -v := by dsimp [a]; field_simp
  let w := T + 1 / a
  have hTw : T < w := lt_add_of_pos_right _ (one_div_pos.mpr ha)
  have hw : 0 < w := hT.trans hTw
  let R (t : ℝ) := 1 - a * (t - T)
  let P (t : ℝ) := e * R t ^ 2
  have hR (t : ℝ) : HasDerivAt R (-a) t := by
    simpa [R] using (((hasDerivAt_id t).sub_const T).const_mul a).const_sub 1
  have hP (t : ℝ) : HasDerivAt P (-(2 * e * a) * R t) t := by
    convert (((hR t).pow 2).const_mul e) using 1
    ring
  have hP' : deriv P = fun t => -(2 * e * a) * R t := funext fun t => (hP t).deriv
  have hP'' (t : ℝ) : HasDerivAt (deriv P) (2 * e * a ^ 2) t := by
    rw [hP']
    convert (hR t).const_mul (-(2 * e * a)) using 1
    ring
  have hPc : ContDiff ℝ 1 P := by dsimp [P, R]; fun_prop
  have hRw : R w = 0 := by
    dsimp [R, w]
    rw [add_sub_cancel_left T (1 / a), mul_one_div_cancel ha.ne', sub_self]
  let p := joinAt w P (fun _ => 0)
  have hp : ContDiff ℝ 1 p := contDiff_joinAt hPc contDiff_const (by simp [P, hRw])
    (by simp [hP', hRw])
  have hpT : p T = e := by
    simp [p, joinAt, hTw.le, P, R]
  have hvT : deriv p T = deriv f T := by
    have h := (joinAt_eventually_left (f := P) (g := fun _ => 0) hTw).deriv_eq
    change deriv p T = deriv P T at h
    rw [h, hP', hae]
    simp [R, v]
  let u := joinAt T f p
  have hu : ContDiff ℝ 1 u :=
    contDiff_joinAt (hf.of_le (by decide)) hp (hfT.trans hpT.symm) hvT.symm
  have huf : u =ᶠ[𝓝 (0 : ℝ)] f := joinAt_eventually_left hT
  let l := joinAt 0 (fun _ => b) u
  have hc₁ : ContDiff ℝ 1 l := contDiff_joinAt contDiff_const hu
    (huf.eq_of_nhds.trans hf₀).symm (by simp [huf.deriv_eq, hv₀])
  have hleft (t : ℝ) (ht : t ≤ 0) : l t = b := by simp [l, joinAt, ht]
  have hright (t : ℝ) (ht : w ≤ t) : l t = 0 := by
    rcases ht.eq_or_lt with h | h
    · subst t
      simp [l, u, p, joinAt, Set.piecewise, hw.not_ge, hTw.not_ge, P, hRw]
    · simp [l, u, p, joinAt, Set.piecewise, (hw.trans h).not_ge, (hTw.trans h).not_ge, h.not_ge]
  have hmid (t : ℝ) (hlt : 0 < t) (htT : t ≤ T) : l t = f t := by
    simp [l, u, joinAt, Set.piecewise, hlt.not_ge, htT]
  have hpoly (t : ℝ) (htT : T < t) (htw : t ≤ w) : l t = P t := by
    simp [l, u, p, joinAt, Set.piecewise, (hT.trans htT).not_ge, htT.not_ge, htw]
  have hRrange (t : ℝ) (htT : T ≤ t) (htw : t ≤ w) : R t ∈ Set.Icc 0 1 := by
    have hmono : Antitone R := fun t₁ t₂ h => by
      dsimp [R]
      gcongr
    exact ⟨hRw ▸ hmono htw, by simpa [R] using hmono htT⟩
  have hPrange (t : ℝ) (htT : T ≤ t) (htw : t ≤ w) : P t ∈ Set.Icc 0 b := by
    have hr := hRrange t htT htw
    have hr₂ : R t ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hr.1 hr.2 2
    dsimp [P]
    exact ⟨by positivity, (mul_le_of_le_one_right he.le (by simpa using hr₂)).trans heqb.le⟩
  have hbound (t : ℝ) : l t ∈ Set.Icc 0 b := by
    rcases le_or_gt t 0 with h | h
    · rw [hleft t h]
      exact ⟨hb.le, le_rfl⟩
    rcases le_or_gt t T with hT' | hT'
    · rw [hmid t h hT']
      exact ⟨he.le.trans (hfbounds t ⟨h.le, hT'⟩).1, (hfbounds t ⟨h.le, hT'⟩).2⟩
    rcases le_or_gt t w with hw' | hw'
    · rw [hpoly t hT' hw']
      exact hPrange t hT'.le hw'
    · rw [hright t hw'.le]
      exact ⟨le_rfl, hb.le⟩
  have hbranch (t : ℝ) (ht : t ∉ ({0, T, w} : Set ℝ)) :
      (t < 0 ∧ l =ᶠ[𝓝 t] fun _ => b) ∨
        (0 < t ∧ t < T ∧ l =ᶠ[𝓝 t] f) ∨
        (T < t ∧ t < w ∧ l =ᶠ[𝓝 t] P) ∨
        (w < t ∧ l =ᶠ[𝓝 t] fun _ => 0) := by
    have hn₀ : t ≠ 0 := fun h => ht (by simp [h])
    have hnT : t ≠ T := fun h => ht (by simp [h])
    have hnw : t ≠ w := fun h => ht (by simp [h])
    rcases lt_or_gt_of_ne hn₀ with h | h
    · exact .inl ⟨h, joinAt_eventually_left h⟩
    have hu' : l =ᶠ[𝓝 t] u := joinAt_eventually_right h
    rcases lt_or_gt_of_ne hnT with hT' | hT'
    · exact .inr (.inl ⟨h, hT', hu'.trans (joinAt_eventually_left hT')⟩)
    have hp' : l =ᶠ[𝓝 t] p := hu'.trans (joinAt_eventually_right hT')
    rcases lt_or_gt_of_ne hnw with hw' | hw'
    · exact .inr (.inr (.inl ⟨hT', hw', hp'.trans (joinAt_eventually_left hw')⟩))
    · exact .inr (.inr (.inr ⟨hw', hp'.trans (joinAt_eventually_right hw')⟩))
  refine ⟨w, hw, l, {0, T, w}, by simp, by simp, hc₁, hbound, hleft, hright, ?_, ?_⟩
  · intro t ht
    rcases hbranch t ht with ⟨_, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, heq⟩
    · exact (differentiableAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (heq.deriv.trans (Filter.EventuallyEq.of_eq (by simp)))
    · exact (hf.differentiable_deriv_two t).congr_of_eventuallyEq heq.deriv
    · exact (hP'' t).differentiableAt.congr_of_eventuallyEq heq.deriv
    · exact (differentiableAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (heq.deriv.trans (Filter.EventuallyEq.of_eq (by simp)))
  · intro t ht htw
    rcases hbranch t ht with ⟨_, heq⟩ | ⟨h₀, hT', heq⟩ | ⟨hT', hw', heq⟩ | ⟨hw', _⟩
    · rw [heq.eq_of_nhds, heq.deriv_eq, heq.deriv.deriv_eq]
      simpa using hqb.le
    · rw [heq.eq_of_nhds, heq.deriv_eq, heq.deriv.deriv_eq, hf'' t]
      have hle := mul_nonneg_of_nonpos_of_nonpos hc (hfv t ⟨h₀, hT'.le⟩).le
      linarith
    · rw [heq.eq_of_nhds, heq.deriv_eq, heq.deriv.deriv_eq, (hP'' t).deriv, hP']
      have hRt := (hRrange t hT'.le hw'.le).1
      have hPdn : -(2 * e * a) * R t ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hRt
      have hcv := mul_nonneg_of_nonpos_of_nonpos hc hPdn
      have hvel := hE T
      rw [hfT] at hvel
      change v ^ 2 / 2 + Q e = Q b at hvel
      have hratio : 2 * e * a ^ 2 = v ^ 2 / (2 * e) := by dsimp [a]; field_simp
      have hacc : C ≤ 2 * e * a ^ 2 := by
        rw [hratio, le_div_iff₀ (by positivity)]
        linarith
      have hq := hqC (P t) ⟨(hPrange t hT'.le hw'.le).1, (hPrange t hT'.le hw'.le).2.trans hb₁⟩
      linarith
    · exact (hw'.not_ge htw.le).elim

private lemma profile_exists_of_super {g : ℝ → ℝ → ℝ} {α μ μs c B : ℝ}
    (hg : IsSterileMaleReaction g α μ μs) (hc : c ≤ 0) {m u : ℝ → ℝ}
    (hm : Continuous m) (hmB : ∀ x, m x ∈ Set.Icc 0 B) (hmb : Tendsto m atBot (𝓝 0))
    (hu : ContDiff ℝ 1 u) (huu : ∀ x, u x ∈ Set.Icc 0 1)
    (hub : Tendsto u atBot (𝓝 1)) (hut : Tendsto u atTop (𝓝 0))
    {S : Set ℝ} (hS : S.Finite) (hu₂ : ∀ x ∉ S, DifferentiableAt ℝ (deriv u) x)
    (hsup : ∀ x ∉ S, g (u x) (m x) ≤ -c * deriv u x - deriv (deriv u) x) :
    ∃ f, ContDiff ℝ 2 f ∧ (∀ x, f x ∈ Set.Icc 0 1) ∧
      (∀ x, -c * deriv f x - deriv (deriv f) x = g (f x) (m x)) ∧
      Tendsto f atBot (𝓝 1) ∧ Tendsto f atTop (𝓝 0) := by
  obtain ⟨f, hf, hfr, hfu, hode, hmax⟩ :=
    exists_profile_below hg hm hmB hu huu hS hu₂ hsup
  refine ⟨f, hf, hfr, hode, tendsto_order.2 ⟨?_, ?_⟩, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro b₀ hb₀
    obtain ⟨b, ε, hbb, hb, hb₁, hε, q, Q, ⟨K, hK⟩, hQ, hq, hqb, hpeak⟩ :=
      exists_reaction_primitive_peak hg hb₀
    obtain ⟨δ, hδ, hunif⟩ := hg.uniform_in_sterile_density ε hε
    obtain ⟨w, _, l, T, hT, hwT, hl, hlr, hlb, hlz, hl₂, hli⟩ :=
      lower_barrier hc hb hb₁.le hqb hK hQ hpeak
    obtain ⟨A, hA⟩ := eventually_atBot.mp
      (((tendsto_order.1 hub).1 b hb₁).and ((tendsto_order.1 hmb).2 δ hδ))
    let a := A - w
    let v (x : ℝ) := l (x - a)
    have hv : ContDiff ℝ 1 v := hl.comp (contDiff_id.sub contDiff_const)
    have hvu (x : ℝ) : v x ∈ Set.Icc 0 1 := ⟨(hlr _).1, (hlr _).2.trans hb₁.le⟩
    have hvu' (x : ℝ) : v x ≤ u x := by
      rcases le_or_gt w (x - a) with h | h
      · exact (hlz _ h).trans_le (huu x).1
      · have hx : x ≤ A := by dsimp [a] at h; linarith
        exact (hlr _).2.trans (hA x hx).1.le
    let U := (fun t => t + a) '' T
    have hUd (x : ℝ) (hx : x ∉ U) : x - a ∉ T := by
      intro h
      exact hx ⟨x - a, h, sub_add_cancel x a⟩
    have hshift (x : ℝ) : HasDerivAt (fun x => x - a) 1 x := (hasDerivAt_id x).sub_const a
    have hv' : deriv v = fun x => deriv l (x - a) := by
      funext x
      change deriv (l ∘ (fun t => t - a)) x = _
      simpa only [mul_one] using
        (((hl.differentiable one_ne_zero _).hasDerivAt).comp x (hshift x)).deriv
    have hv'' (x : ℝ) (hx : x ∉ U) :
        HasDerivAt (deriv v) (deriv (deriv l) (x - a)) x := by
      rw [hv']
      change HasDerivAt (deriv l ∘ (fun t => t - a)) _ x
      simpa only [mul_one] using
        ((hl₂ _ (hUd x hx)).hasDerivAt.comp x (hshift x))
    have hsub (x : ℝ) (hx : x ∉ U) : -c * deriv v x - deriv (deriv v) x ≤ g (v x) (m x) := by
      have hxw : x - a ≠ w := fun h => hUd x hx (by rwa [h])
      rcases lt_or_gt_of_ne hxw with h | h
      · have hxA : x ≤ A := by dsimp [a] at h; linarith
        have hnonneg := (hmB x).1
        have hclose := hunif (v x) (hvu x) (m x) hnonneg 0 le_rfl (by
          simpa [abs_of_nonneg hnonneg] using (hA x hxA).2)
        rw [(hv'' x hx).deriv, hv']
        apply (hli _ (hUd x hx) h).trans
        change q (v x) ≤ g (v x) (m x)
        rw [hq _ (hvu x)]
        linarith [(abs_lt.mp hclose).1]
      · have heq : v =ᶠ[𝓝 x] fun _ => 0 := by
          have hc : Continuous (fun y : ℝ => y - a) := continuous_id.sub continuous_const
          have hp := eventually_const_lt hc h
          filter_upwards [hp] with y hy
          exact hlz _ hy.le
        rw [heq.eq_of_nhds, heq.deriv_eq, heq.deriv.deriv_eq, hg.zero_female_density _ (hmB x).1]
        simp
    have hvf := hmax v hv hvu hvu' U (hT.image _) (fun x hx => (hv'' x hx).differentiableAt) hsub
    filter_upwards [eventually_le_atBot a] with x hx
    have hz : v x = b := hlb _ (sub_nonpos.mpr hx)
    exact hbb.trans_le (hz ▸ hvf x)
  · exact fun y hy => .of_forall fun x => (hfr x).2.trans_lt hy
  · exact fun y hy => .of_forall fun x => hy.trans_le (hfr x).1
  · intro y hy
    filter_upwards [(tendsto_order.1 hut).2 y hy] with x hx
    exact (hfu x).trans_lt hx

private lemma exists_suppression_bound {g : ℝ → ℝ → ℝ} {α μ μs : ℝ}
    (hg : IsSterileMaleReaction g α μ μs) :
    ∃ κ e R : ℝ, 0 < κ ∧ 0 < e ∧ e ≤ 1 ∧ 0 ≤ R ∧
      ∀ f ∈ Set.Icc 0 1, ∀ m ∈ Set.Ici 0, (f ≤ e ∨ R ≤ m) → g f m ≤ -κ * f := by
  let k := -(derivWithin (fun f => g f 0) (Set.Icc 0 1) 0) / 2
  have hk : 0 < k := by dsimp [k]; linarith [hg.stable_zero]
  have hgdiff : ContDiffOn ℝ 1 (fun t => g t 0) (Set.Icc 0 1) :=
    hg.smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ ht => ⟨ht, le_rfl⟩)
  have hd := (hgdiff.differentiableOn one_ne_zero 0 ⟨le_rfl, zero_le_one⟩).hasDerivWithinAt
  have hder : derivWithin (fun f => g f 0) (Set.Icc 0 1) 0 < -k := by
    dsimp [k]
    linarith [hg.stable_zero]
  have hnear := eventually_nhdsWithin_iff.1 (hd.limsup_slope_le hder)
  obtain ⟨d, hd₀, hnear⟩ := exists_right_interval hnear
  let e := min d 1
  have he : 0 < e := lt_min hd₀ zero_lt_one
  have he₁ : e ≤ 1 := min_le_right _ _
  have hsmall (f : ℝ) (hf : f ∈ Set.Icc 0 e) : g f 0 ≤ -k * f := by
    rcases hf.1.eq_or_lt with h | h
    · subst f
      simp [hg.root_zero]
    · have hs := hnear f ⟨hf.1, hf.2.trans (min_le_left _ _)⟩
        ⟨⟨hf.1, hf.2.trans he₁⟩, by simpa using h.ne'⟩
      rw [slope_def_field, hg.root_zero, sub_zero, sub_zero] at hs
      exact (div_lt_iff₀ h).1 hs |>.le
  let η := μ * e / 2
  have hη : 0 < η := half_pos (mul_pos hg.female_death_pos he)
  let G (n : ℕ) := Set.IccExtend (zero_le_one : (0 : ℝ) ≤ 1) (fun f => g f n)
  have hGc (n : ℕ) : Continuous (G n) := continuous_IccExtend_iff.mpr
    (continuousOn_iff_continuous_domRestrict.mp
      (hg.smooth.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hf => ⟨hf, Set.mem_Ici.mpr (Nat.cast_nonneg n)⟩)))
  have hG (n : ℕ) (f : ℝ) (hf : f ∈ Set.Icc 0 1) : G n f = g f n :=
    Set.IccExtend_of_mem _ _ hf
  let U (n : ℕ) := {f | G n f < -η}
  have hU (n : ℕ) : IsOpen (U n) := isOpen_lt (hGc n) continuous_const
  have hcover : Set.Icc e 1 ⊆ ⋃ n, U n := by
    intro f hf
    have hfr : f ∈ Set.Icc 0 1 := ⟨he.le.trans hf.1, hf.2⟩
    have hηf : -μ * f < -η := by
      have hμ := mul_le_mul_of_nonneg_left hf.1 hg.female_death_pos.le
      dsimp [η] at *
      linarith
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 (hg.saturation f hfr)).2 _ hηf)
    obtain ⟨n, hn⟩ := exists_nat_ge N
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    change G n f < -η
    rw [hG n f hfr]
    exact hN n hn
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover U hU hcover
  let N := F.sup id
  let κ := min k η
  have hκ : 0 < κ := lt_min hk hη
  refine ⟨κ, e, N, hκ, he, he₁, Nat.cast_nonneg _, ?_⟩
  intro f hf m hm h
  rcases le_or_gt f e with hfe | hfe
  · have hmono := reaction_antitone hg hf (Set.mem_Ici.mpr le_rfl) hm hm
    have hle := hmono.trans (hsmall f ⟨hf.1, hfe⟩)
    have hmul := mul_le_mul_of_nonneg_right (min_le_left k η) hf.1
    linarith
  · have hmN := h.resolve_left hfe.not_ge
    obtain ⟨n, hn, hfn⟩ := Set.mem_iUnion₂.1 (hF ⟨hfe.le, hf.2⟩)
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast Finset.le_sup (f := id) hn
    have hn₀ : (n : ℝ) ∈ Set.Ici 0 := Nat.cast_nonneg n
    have hmono := reaction_antitone hg hf hn₀ hm (hnN.trans hmN)
    change G n f < -η at hfn
    rw [hG n f hf] at hfn
    have hle := hmono.trans hfn.le
    have hmul := (mul_le_of_le_one_right hκ.le hf.2).trans (min_le_right k η)
    linarith

private lemma exists_upper_barrier {g : ℝ → ℝ → ℝ} {α μ μs c : ℝ}
    (hg : IsSterileMaleReaction g α μ μs) (hc : c ≤ 0) :
    ∃ R T : ℝ, 0 ≤ R ∧ 0 < T ∧ ∃ u : ℝ → ℝ, ContDiff ℝ 1 u ∧
      (∀ x, u x ∈ Set.Icc 0 1) ∧ Tendsto u atBot (𝓝 1) ∧ Tendsto u atTop (𝓝 0) ∧
      (∀ x ≠ 0, DifferentiableAt ℝ (deriv u) x) ∧
      ∀ m : ℝ → ℝ, (∀ x, 0 ≤ m x) → (∀ x ∈ Set.Icc 0 T, R ≤ m x) →
        ∀ x ≠ 0, g (u x) (m x) ≤ -c * deriv u x - deriv (deriv u) x := by
  obtain ⟨κ, e, R, hκ, he, _, hR, hsup⟩ := exists_suppression_bound hg
  let a := min 1 (κ / (1 - c))
  have hc' : 0 < 1 - c := by linarith
  have ha : 0 < a := lt_min zero_lt_one (div_pos hκ hc')
  have ha₁ : a ≤ 1 := min_le_left _ _
  have haκ : a * (1 - c) ≤ κ := (le_div_iff₀ hc').1 (min_le_right _ _)
  have hbudget : -c * a + a ^ 2 ≤ κ := by
    have hh := mul_le_mul_of_nonneg_left ha₁ ha.le
    nlinarith only [haκ, hh]
  let ψ (x : ℝ) := x + Real.exp (-x) - 1
  let b (x : ℝ) := 1 - Real.exp (-x)
  let P (x : ℝ) := Real.exp (-a * ψ x)
  have hψ' (x : ℝ) : HasDerivAt ψ (b x) x := by
    have hd : HasDerivAt ψ (1 + Real.exp (-x) * -1) x :=
      ((hasDerivAt_id x).add (hasDerivAt_neg x).exp).sub_const 1
    convert hd using 1
    dsimp [b]
    ring
  have hb' (x : ℝ) : HasDerivAt b (Real.exp (-x)) x := by
    have hd : HasDerivAt b (-(Real.exp (-x) * -1)) x := (hasDerivAt_neg x).exp.const_sub 1
    convert hd using 1
    ring
  have hP' (x : ℝ) : HasDerivAt P (-a * b x * P x) x := by
    convert ((hψ' x).const_mul (-a)).exp using 1
    ring
  have hPd : deriv P = fun x => -a * b x * P x := funext fun x => (hP' x).deriv
  have hP'' (x : ℝ) :
      HasDerivAt (deriv P) ((a ^ 2 * (b x) ^ 2 - a * Real.exp (-x)) * P x) x := by
    rw [hPd]
    convert (((hb' x).const_mul (-a)).mul (hP' x)) using 1
    ring
  have hPc : ContDiff ℝ 1 P := by dsimp [P, ψ]; fun_prop
  have hP0 : P 0 = 1 := by simp [P, ψ]
  have hPd0 : deriv P 0 = 0 := by simp [hPd, b]
  let u := joinAt 0 (fun _ => 1) P
  have hu : ContDiff ℝ 1 u := contDiff_joinAt contDiff_const hPc hP0.symm (by simp [hPd0])
  have hPu (x : ℝ) (hx : 0 ≤ x) : P x ∈ Set.Icc 0 1 := by
    have hψ : 0 ≤ ψ x := by
      dsimp [ψ]
      linarith [Real.add_one_le_exp (-x)]
    exact ⟨(Real.exp_pos _).le,
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ha.le) hψ)⟩
  have huu (x : ℝ) : u x ∈ Set.Icc 0 1 := by
    rcases le_or_gt x 0 with hx | hx
    · simp [u, joinAt, hx]
    · simpa [u, joinAt, Set.piecewise, hx.not_ge] using hPu x hx.le
  have hlim : Tendsto P atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    have h : Tendsto (fun x : ℝ => -a * (x - 1)) atTop atBot :=
      (tendsto_atTop_add_const_right _ (-1) tendsto_id).const_mul_atTop_of_neg (neg_neg_of_pos ha)
    apply tendsto_atBot_mono _ h
    intro x
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr ha.le)
    dsimp [ψ]
    linarith [Real.exp_pos (-x)]
  obtain ⟨d, hd⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 e he)
  let T := max d 1
  have hT : 0 < T := zero_lt_one.trans_le (le_max_right _ _)
  have hub : Tendsto u atBot (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    simp [u, joinAt, hx]
  have hut : Tendsto u atTop (𝓝 0) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp [u, joinAt, hx.not_ge]
  refine ⟨R, T, hR, hT, u, hu, huu, hub, hut, ?_, ?_⟩
  · intro x hx
    rcases lt_or_gt_of_ne hx with hx | hx
    · have heq : u =ᶠ[𝓝 x] fun _ => 1 := joinAt_eventually_left hx
      exact (differentiableAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (heq.deriv.trans (Filter.EventuallyEq.of_eq (by simp)))
    · exact (hP'' x).differentiableAt.congr_of_eventuallyEq (joinAt_eventually_right hx).deriv
  · intro m hm hmR x hx
    rcases lt_or_gt_of_ne hx with hx | hx
    · have heq : u =ᶠ[𝓝 x] fun _ => 1 := joinAt_eventually_left hx
      rw [heq.eq_of_nhds, heq.deriv_eq, heq.deriv.deriv_eq]
      simpa using (reaction_antitone hg ⟨zero_le_one, le_rfl⟩
        le_rfl (hm x) (hm x)).trans_eq hg.root_one
    · have heq : u =ᶠ[𝓝 x] P := joinAt_eventually_right hx
      rw [heq.eq_of_nhds, heq.deriv_eq, heq.deriv.deriv_eq, (hP'' x).deriv, hPd]
      have hqual : P x ≤ e ∨ R ≤ m x := by
        rcases le_or_gt x T with h | h
        · exact Or.inr (hmR x ⟨hx.le, h⟩)
        · exact Or.inl (hd x ((le_max_left _ _).trans h.le)).le
      apply (hsup _ (hPu x hx.le) _ (hm x) hqual).trans
      have hexp := Real.exp_le_one_iff.2 (neg_nonpos.2 hx.le)
      have hbx : b x ∈ Set.Icc 0 1 := by dsimp [b]; constructor <;> linarith [Real.exp_pos (-x)]
      have hb₂ : (b x) ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hbx.1 hbx.2 2
      have hbpart := mul_le_mul_of_nonneg_left hbx.2 (mul_nonneg (neg_nonneg.2 hc) ha.le)
      have hbsq := mul_le_mul_of_nonneg_left hb₂ (sq_nonneg a)
      have hpositive := mul_nonneg ha.le (Real.exp_pos (-x)).le
      have hcoef : -κ ≤ -c * (-a * b x) - (a ^ 2 * (b x) ^ 2 - a * Real.exp (-x)) := by
        nlinarith only [hbpart, hbsq, hbudget, hpositive]
      calc
        _ ≤ (-c * (-a * b x) - (a ^ 2 * (b x) ^ 2 - a * Real.exp (-x))) * P x :=
          mul_le_mul_of_nonneg_right hcoef (hPu x hx.le).1
        _ = _ := by ring

private lemma carpetStep_mono {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Monotone (carpetStep r s) := by
  apply monotone_of_deriv_nonneg ((contDiff_carpetStep r s).differentiable one_ne_zero)
  intro x
  rw [(hasDerivAt_carpetStep r s x).deriv]
  exact (div_pos (Real.exp_pos _) (add_pos hr hs)).le

private lemma carpetDensity_bound {r s L M : ℝ} (hr : 0 < r) (hs : 0 < s) (hL : 0 ≤ L)
    (hM : 0 ≤ M) (x : ℝ) : carpetDensity r s L M x ∈ Set.Icc 0 (M / (r * s)) := by
  obtain ⟨hb, ht⟩ := carpetStep_limits hr hs
  have hmono := carpetStep_mono hr hs
  have hstep₀ (y : ℝ) : 0 ≤ carpetStep r s y :=
    le_of_tendsto hb ((eventually_le_atBot y).mono fun _ h => hmono h)
  have hstep₁ (y : ℝ) : carpetStep r s y ≤ 1 / (r * s) :=
    ge_of_tendsto ht ((eventually_ge_atTop y).mono fun _ h => hmono h)
  constructor
  · exact mul_nonneg hM (sub_nonneg.mpr (hmono (sub_le_self x hL)))
  · rw [carpetDensity, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left
      ((sub_le_self _ (hstep₀ (x - L))).trans (hstep₁ x)) hM

private lemma carpetDensity_mono {r s L W M N : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hL : 0 ≤ L) (hLW : L ≤ W) (hMN : M ≤ N) (hN : 0 ≤ N) :
    carpetDensity r s L M ≤ carpetDensity r s W N := by
  intro x
  have hmono := carpetStep_mono hr hs
  exact mul_le_mul_of_nonneg_right hMN (sub_nonneg.2 (hmono (sub_le_self x hL))) |>.trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (hmono (sub_le_sub_left hLW x)) _) hN)

private lemma carpetDensity_pos {r s L : ℝ} (hr : 0 < r) (hs : 0 < s) (hL : 0 < L)
    (x : ℝ) : 0 < carpetDensity r s L 1 x := by
  have hstrict : StrictMono (carpetStep r s) := by
    apply strictMono_of_deriv_pos
    intro t
    rw [(hasDerivAt_carpetStep r s t).deriv]
    exact div_pos (Real.exp_pos _) (add_pos hr hs)
  simpa [carpetDensity] using sub_pos.mpr (hstrict (sub_lt_self x hL))

private lemma wave_of_carpet_supersolution {g : ℝ → ℝ → ℝ} {α μ μs c L M r s : ℝ}
    (hg : IsSterileMaleReaction g α μ μs) (hc : c ≤ 0) (hL : 0 < L) (hM : 0 < M)
    (hr : 0 < r) (hs : 0 < s) (hc' : s - r = c) (hrs : r * s = μs)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (huu : ∀ x, u x ∈ Set.Icc 0 1)
    (hub : Tendsto u atBot (𝓝 1)) (hut : Tendsto u atTop (𝓝 0))
    {S : Set ℝ} (hS : S.Finite) (hu₂ : ∀ x ∉ S, DifferentiableAt ℝ (deriv u) x)
    (hsup : ∀ x ∉ S, g (u x) (carpetDensity r s L M x) ≤ -c * deriv u x - deriv (deriv u) x) :
    ∃ f m, IsRollingCarpetWave g μs c L M f m := by
  let m := carpetDensity r s L M
  obtain ⟨hm, hm₂⟩ := carpetDensity_smooth (L := L) (M := M) hr hs
  obtain ⟨hmb, hmt⟩ := carpetDensity_limits (L := L) (M := M) hr hs
  have hmu (x : ℝ) : m x ∈ Set.Icc 0 (M / μs) :=
    hrs ▸ carpetDensity_bound hr hs hL.le hM.le x
  obtain ⟨f, hf, hfu, hfode, hfb, hft⟩ :=
    profile_exists_of_super hg hc hm.continuous hmu hmb hu huu hub hut hS hu₂ hsup
  refine ⟨f, m, hf, hm, hm₂, fun x => ⟨hfu x, hmu x⟩, hfode, ?_, hfb, hft, hmb, hmt⟩
  intro x hx₀ hxL
  have he := second_carpetDensity (M := M) hr hs hL hx₀ hxL
  rw [hc', hrs] at he
  linarith

private lemma wave_exists_for_some_rate {g : ℝ → ℝ → ℝ} {α μ μs c L : ℝ}
    (hg : IsSterileMaleReaction g α μ μs) (hc : c ≤ 0) (hL : 0 < L) :
    ∃ M > 0, ∃ f m, IsRollingCarpetWave g μs c L M f m := by
  obtain ⟨r, s, hr, hs, hc', hrs, _⟩ := exists_carpet_roots c hg.sterile_death_pos
  obtain ⟨R, T, hR, hT, u, hu, huu, hub, hut, hu₂, hsup⟩ := exists_upper_barrier hg hc
  obtain ⟨z, _, hz⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hT.le⟩
    ((carpetDensity_smooth (L := L) (M := 1) hr hs).1.continuous.continuousOn)
  let d := carpetDensity r s L 1 z
  have hd : 0 < d := carpetDensity_pos hr hs hL z
  let M := (R + 1) / d
  have hM : 0 < M := div_pos (by linarith) hd
  have hmr (x : ℝ) (hx : x ∈ Set.Icc 0 T) : R ≤ carpetDensity r s L M x := by
    have hle := mul_le_mul_of_nonneg_left (hz hx) hM.le
    have hl : M * d = R + 1 := div_mul_cancel₀ _ hd.ne'
    change M * d ≤ M * carpetDensity r s L 1 x at hle
    simp only [carpetDensity, one_mul] at hle ⊢
    rw [hl] at hle
    linarith
  refine ⟨M, hM, wave_of_carpet_supersolution hg hc hL hM hr hs hc' hrs hu huu hub hut
    (S := {0}) (by simp) (fun x hx => hu₂ x (by simpa using hx)) ?_⟩
  intro x hx
  exact hsup _ (fun y => (carpetDensity_bound hr hs hL.le hM.le y).1) hmr x (by simpa using hx)

private lemma wave_transfer {g : ℝ → ℝ → ℝ} {α μ μs c L W M N : ℝ}
    (hg : IsSterileMaleReaction g α μ μs) (hc : c ≤ 0) (hL : 0 < L) (hM : 0 < M)
    (hLW : L ≤ W) (hMN : M ≤ N) :
    (∃ f m, IsRollingCarpetWave g μs c L M f m) →
      ∃ f m, IsRollingCarpetWave g μs c W N f m := by
  rintro ⟨f, m, hf, hm, hm₂, hfr, hfode, hmEq, hfb, hft, hmb, hmt⟩
  obtain ⟨r, s, hr, hs, hc', hrs, _⟩ := exists_carpet_roots c hg.sterile_death_pos
  obtain ⟨hn₁, hn₂⟩ := carpetDensity_smooth (L := L) (M := M) hr hs
  obtain ⟨hnb, hnt⟩ := carpetDensity_limits (L := L) (M := M) hr hs
  have heq : m = carpetDensity r s L M := by
    refine carpetDensity_unique (c := c) hg.sterile_death_pos hm hn₁ hm₂ hn₂ hmb hmt hnb hnt
      fun x hx₀ hxL => ?_
    calc
      _ = (Set.Ioo 0 L).indicator (fun _ => M) x := by rw [hmEq x hx₀ hxL, sub_add_cancel]
      _ = _ := by rw [← hc', ← hrs, second_carpetDensity (M := M) hr hs hL hx₀ hxL]
  have hN := hM.trans_le hMN
  have hmo (x : ℝ) : m x ≤ carpetDensity r s W N x := by
    rw [heq]
    exact carpetDensity_mono hr hs hL.le hLW hMN hN.le x
  refine wave_of_carpet_supersolution hg hc (hL.trans_le hLW) hN hr hs hc' hrs
    (hf.of_le (by decide)) (fun x => (hfr x).1) hfb hft
    (S := ∅) (by simp) (fun x _ => hf.differentiable_deriv_two x) ?_
  intro x _
  rw [hfode]
  exact reaction_antitone hg (hfr x).1 (hfr x).2.1
    ((hfr x).2.1.trans (hmo x)) (hmo x)

private lemma threshold_of_wave_rates (wave : ℝ → ℝ → ℝ → Prop)
    {a : ℝ} (ha : 0 < a) {d : ℝ → ℝ} (hd : ∀ c ≤ 0, 0 < d c)
    (hdlim : Tendsto d atBot atTop)
    (hexists : ∀ c ≤ 0, ∀ L > 0, ∃ M > 0, wave c L M)
    (hrate : ∀ c ≤ 0, ∀ L > 0, ∀ M > 0, ∀ N ≥ M, wave c L M → wave c L N)
    (hwidth : ∀ c ≤ 0, ∀ L > 0, ∀ W ≥ L, ∀ M > 0, wave c L M → wave c W M)
    (hlower : ∀ c ≤ 0, ∀ L > 0, ∀ M > 0, wave c L M → a ≤ M ∧ d c / L ≤ M) :
    ∃ threshold : ℝ → ℝ → ℝ,
      (∀ c ≤ 0, ∀ L > 0, 0 < threshold c L) ∧
      (∀ c ≤ 0, ∀ L > 0, ∀ M > 0,
        (threshold c L < M → wave c L M) ∧
        (M < threshold c L → ¬ wave c L M)) ∧
      (∀ c < 0, Tendsto (threshold c) (𝓝[Set.Ioi 0] 0) atTop ∧
        ∃ limitRate : ℝ, 0 < limitRate ∧ Tendsto (threshold c) atTop (𝓝 limitRate)) ∧
      (∀ L > 0, Tendsto (fun c => threshold c L) atBot atTop) := by
  let rates (c L : ℝ) : Set ℝ := {M | 0 < M ∧ wave c L M}
  let threshold (c L : ℝ) : ℝ := sInf (rates c L)
  have nonempty {c L : ℝ} (hc : c ≤ 0) (hL : 0 < L) : (rates c L).Nonempty :=
    hexists c hc L hL
  have lower {c L : ℝ} (hc : c ≤ 0) (hL : 0 < L) :
      ∀ M ∈ rates c L, a ≤ M ∧ d c / L ≤ M :=
    fun M hM => hlower c hc L hL M hM.1 hM.2
  have bounded {c L : ℝ} (hc : c ≤ 0) (hL : 0 < L) : BddBelow (rates c L) :=
    ⟨a, fun M hM => (lower hc hL M hM).1⟩
  have lower_uniform {c L : ℝ} (hc : c ≤ 0) (hL : 0 < L) : a ≤ threshold c L :=
    le_csInf (nonempty hc hL) fun M hM => (lower hc hL M hM).1
  have lower_width {c L : ℝ} (hc : c ≤ 0) (hL : 0 < L) : d c / L ≤ threshold c L :=
    le_csInf (nonempty hc hL) fun M hM => (lower hc hL M hM).2
  refine ⟨threshold, fun c hc L hL => ha.trans_le (lower_uniform hc hL), ?_, ?_, ?_⟩
  · intro c hc L hL M hM
    constructor
    · intro h
      obtain ⟨N, hN, hNM⟩ := exists_lt_of_csInf_lt (nonempty hc hL) h
      exact hrate c hc L hL N hN.1 M hNM.le hN.2
    · intro h hw
      exact (not_lt_of_ge (csInf_le (bounded hc hL) ⟨hM, hw⟩ : threshold c L ≤ M)) h
  · intro c hc
    refine ⟨tendsto_atTop.2 fun b => ?_, ?_⟩
    · have hδ : 0 < d c / (max b 1) := div_pos (hd c hc.le) (lt_of_lt_of_le zero_lt_one
        (le_max_right b 1))
      filter_upwards [self_mem_nhdsWithin,
        eventually_lt_nhds hδ |>.filter_mono nhdsWithin_le_nhds] with L hL h
      have hL' : 0 < L := hL
      have hb : 0 < max b 1 := zero_lt_one.trans_le (le_max_right b 1)
      have hbd : max b 1 ≤ d c / L := by
        apply (le_div_iff₀ hL').2
        have := (lt_div_iff₀ hb).1 h
        linarith
      exact (le_max_left b 1).trans (hbd.trans (lower_width hc.le hL'))
    · let t (L : ℝ) : ℝ := threshold c (max L 1)
      have hpos (L : ℝ) : 0 < max L 1 := zero_lt_one.trans_le (le_max_right L 1)
      have hanti : Antitone t := by
        intro L W hLW
        apply le_csInf (nonempty hc.le (hpos L))
        intro M hM
        exact csInf_le (bounded hc.le (hpos W))
          ⟨hM.1, hwidth c hc.le (max L 1) (hpos L) (max W 1)
            (max_le_max hLW le_rfl) M hM.1 hM.2⟩
      have hbound : BddBelow (Set.range t) :=
        ⟨a, fun _ ⟨L, hL⟩ => hL ▸ lower_uniform hc.le (hpos L)⟩
      refine ⟨⨅ L, t L, ha.trans_le (le_ciInf fun L => lower_uniform hc.le (hpos L)), ?_⟩
      apply (tendsto_atTop_ciInf hanti hbound).congr'
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
      exact congrArg (threshold c) (max_eq_left hL)
  · intro L hL
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_le_atBot (0 : ℝ), (tendsto_atTop.1 hdlim) (b * L)]
      with c hc hbc
    exact ((le_div_iff₀ hL).2 hbc).trans (lower_width hc hL)

/-- **Critical release rate for the rolling-carpet sterile-male strategy.** Under
(H3)–(H5), every speed `c ≤ 0` and width `L > 0` admits a finite positive critical
release rate `Π(c, L)`. For positive release rates, a solution of (P₂) exists above
that threshold and does not exist below it. For fixed `c < 0`, the threshold tends
to infinity as `L → 0⁺`, and tends to a positive `Π∞(c)` as `L → +∞`. For fixed
`L > 0`, it tends to infinity as `c → -∞`.

The smooth reaction domain, bistable sign pattern, positive death rates and positive
release rates make the source's physical assumptions explicit. The solution's
interface regularity and sterile-density bounds follow the convention of Proposition 8.
Proposition 10 and its proof define `Π∞(c)` as the large-width limit; Theorem 2 prints
an inconsistent strict inequality against that same symbol. This statement uses
Proposition 10's equality and positivity.

Source: Luis Almeida, Alexis Leculier and Nicolas Vauchelet, "Analysis of the
'Rolling carpet' strategy to eradicate an invasive species", arXiv:2106.11252 (2021),
Theorem 2 and Section 3, https://doi.org/10.48550/arXiv.2106.11252.
Published in SIAM Journal on Mathematical Analysis 55(1) (2023), 275–309,
https://doi.org/10.1137/21m1427243; the locators refer to the arXiv version. -/
public theorem exists_criticalReleaseRate {g : ℝ → ℝ → ℝ} {α μ μs : ℝ}
    (hg : IsSterileMaleReaction g α μ μs) :
    ∃ threshold : ℝ → ℝ → ℝ,
      (∀ c : ℝ, c ≤ 0 → ∀ L : ℝ, 0 < L → 0 < threshold c L) ∧
      (∀ c : ℝ, c ≤ 0 → ∀ L : ℝ, 0 < L → ∀ M : ℝ, 0 < M →
        (threshold c L < M → ∃ f m : ℝ → ℝ, IsRollingCarpetWave g μs c L M f m) ∧
        (M < threshold c L → ¬ ∃ f m : ℝ → ℝ, IsRollingCarpetWave g μs c L M f m)) ∧
      (∀ c : ℝ, c < 0 →
        Tendsto (threshold c) (𝓝[Set.Ioi 0] 0) atTop ∧
        ∃ limitRate : ℝ, 0 < limitRate ∧ Tendsto (threshold c) atTop (𝓝 limitRate)) ∧
      (∀ L : ℝ, 0 < L → Tendsto (fun c => threshold c L) atBot atTop)
    := by
  obtain ⟨δ, hδ, hlower⟩ := wave_rate_lower hg
  let d (c : ℝ) := δ * Real.sqrt (c ^ 2 + 4 * μs)
  have hμs := hg.sterile_death_pos
  have hd (c : ℝ) : 0 < d c := mul_pos hδ (Real.sqrt_pos.mpr (by positivity))
  have hdiv : Tendsto d atBot atTop := by
    apply tendsto_atTop_mono _ (tendsto_neg_atBot_atTop.const_mul_atTop hδ)
    intro c
    have hroot : -c ≤ Real.sqrt (c ^ 2 + 4 * μs) := calc
      -c ≤ |c| := neg_le_abs c
      _ = Real.sqrt (c ^ 2) := (Real.sqrt_sq_eq_abs c).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith)
    exact mul_le_mul_of_nonneg_left hroot hδ.le
  exact threshold_of_wave_rates (fun c L M => ∃ f m, IsRollingCarpetWave g μs c L M f m)
    (mul_pos hδ hμs) (fun c _ => hd c) hdiv
    (fun _ hc _ hL => wave_exists_for_some_rate hg hc hL)
    (fun _ hc _ hL _ hM _ hMN => wave_transfer hg hc hL hM le_rfl hMN)
    (fun _ hc _ hL _ hLW _ hM => wave_transfer hg hc hL hM hLW le_rfl)
    hlower

end WantedExt.Biology.RollingCarpetWanted
