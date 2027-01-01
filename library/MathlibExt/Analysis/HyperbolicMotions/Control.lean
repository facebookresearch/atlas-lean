/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Paths of finite kinetic energy relative to uniform motion

For controls in a finite-dimensional real inner product space, integration from zero to
a fixed nonnegative time takes weakly convergent sequences to convergent displacements.
For any control, starting time, and `ε > 0`, there is an interval of positive length
to the right of that time on which the norm of the displacement increment is at most
`ε` times the square root of the elapsed time.
-/

noncomputable section

open MeasureTheory Set Real Filter Asymptotics
open scoped ENNReal RealInnerProductSpace Topology

namespace HyperbolicMotions

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Square-integrable functions on the real line with values in a normed additive commutative
group `F`, modulo equality almost everywhere for Lebesgue measure. -/
public abbrev Control (F : Type*) [NormedAddCommGroup F] := Lp F 2 (volume : Measure ℝ)

/-- Velocity correction integrated from the initial time. -/
@[expose] public def prim (u : Control F) (t : ℝ) : F := ∫ s in (0 : ℝ)..t, u s

omit [InnerProductSpace ℝ F] in
private lemma integrable_control (u : Control F) (s t : ℝ) : IntervalIntegrable u volume s t := by
  rw [intervalIntegrable_iff]
  have : IsFiniteMeasure (volume.restrict (uIoc s t)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  exact ((Lp.memLp u).restrict _).integrable (by norm_num)

@[fun_prop] private lemma continuous_prim (u : Control F) : Continuous (prim u) :=
  intervalIntegral.continuous_primitive (integrable_control u) 0

@[simp] private lemma prim_zero (u : Control F) : prim u 0 = 0 := by simp [prim]

private lemma prim_sub (u : Control F) {s t : ℝ} (hst : s ≤ t) :
    prim u t - prim u s = ∫ r in Ioc s t, u r := by
  unfold prim
  rw [← intervalIntegral.integral_add_adjacent_intervals (integrable_control u 0 s)
    (integrable_control u s t), add_sub_cancel_left, intervalIntegral.integral_of_le hst]

private def pulse (s t : ℝ) (e : F) : Control F :=
  indicatorConstLp 2 measurableSet_Ioc (measure_Ioc_lt_top (a := s) (b := t)).ne e

variable [FiniteDimensional ℝ F]

private lemma pulse_inner (u : Control F) {s t : ℝ} (hst : s ≤ t) (e : F) :
    ⟪pulse s t e, u⟫ = ⟪e, prim u t - prim u s⟫ := by
  rw [prim_sub u hst, pulse, L2.inner_indicatorConstLp_eq_inner_setIntegral]

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
private lemma norm_pulse {s t : ℝ} (hst : s ≤ t) (e : F) :
    ‖pulse s t e‖ = ‖e‖ * √(t - s) := by
  rw [pulse, norm_indicatorConstLp (by norm_num) (by norm_num), volume_real_Ioc_of_le hst,
    sqrt_eq_rpow]
  norm_num

private lemma norm_prim_sub (u : Control F) {s t : ℝ} (hst : s ≤ t) :
    ‖prim u t - prim u s‖ ≤ √(t - s) * ‖u‖ := by
  have h := real_inner_le_norm (pulse s t (prim u t - prim u s)) u
  rw [pulse_inner u hst, real_inner_self_eq_norm_sq, norm_pulse hst, mul_assoc] at h
  have h0 := norm_nonneg (prim u t - prim u s)
  nlinarith [show 0 ≤ √(t - s) * ‖u‖ by positivity]

/-- For a control `u` in a finite-dimensional real inner product space and `t ≥ 0`, the
displacement up to time `t` has norm at most `√t * ‖u‖`. -/
public lemma norm_prim (u : Control F) {t : ℝ} (ht : 0 ≤ t) : ‖prim u t‖ ≤ √t * ‖u‖ := by
  simpa using norm_prim_sub u ht

/-- For controls `u` and `v` in a finite-dimensional real inner product space and `t ≥ 0`, the
primitive of their sum at `t` is the sum of their primitives at `t`. -/
public lemma prim_add (u v : Control F) {t : ℝ} (ht : 0 ≤ t) :
    prim (u + v) t = prim u t + prim v t := by
  apply ext_inner_left ℝ
  intro e
  have h := inner_add_right (𝕜 := ℝ) (pulse 0 t e) u v
  simpa only [pulse_inner _ ht, prim_zero, sub_zero, inner_add_right] using h

/-- For a control in a finite-dimensional real inner product space and `t ≥ 0`, taking its
primitive at `t` commutes with multiplication by any real scalar. -/
public lemma prim_smul (c : ℝ) (u : Control F) {t : ℝ} (ht : 0 ≤ t) :
    prim (c • u) t = c • prim u t := by
  apply ext_inner_left ℝ
  intro e
  have h := real_inner_smul_right (pulse 0 t e) u c
  simpa only [pulse_inner _ ht, prim_zero, sub_zero, real_inner_smul_right] using h

/-- For controls with values in a finite-dimensional real inner product space, if the inner
products of `u n` with every fixed control converge to those of `w`, then for each `t ≥ 0` the
primitives at `t` converge in norm to `prim w t`. -/
public lemma prim_tendsto {u : ℕ → Control F} {w : Control F}
    (hu : ∀ e, Tendsto (fun n ↦ ⟪u n, e⟫) atTop (𝓝 ⟪w, e⟫)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n ↦ prim (u n) t) atTop (𝓝 (prim w t)) := by
  let b := stdOrthonormalBasis ℝ F
  have h (e : F) : Tendsto (fun n ↦ ⟪e, prim (u n) t⟫) atTop (𝓝 ⟪e, prim w t⟫) := by
    simpa only [real_inner_comm (pulse 0 t e), pulse_inner _ ht, prim_zero, sub_zero]
      using hu (pulse 0 t e)
  simpa only [b.sum_repr'] using tendsto_finsetSum (s := Finset.univ)
    (fun i _ ↦ (h (b i)).smul (tendsto_const_nhds (x := b i)))

omit [FiniteDimensional ℝ F] in
private lemma local_energy (u : Control F) (a b : ℝ) :
    ∃ w : Control F, (∀ t, a ≤ t → t ≤ b → prim w t - prim w a = prim u t - prim u a) ∧
      ‖w‖ ^ 2 = ∫ t in Ioc a b, ‖u t‖ ^ 2 := by
  let w := ((Lp.memLp u).indicator (s := Ioc a b) measurableSet_Ioc.nullMeasurableSet).toLp _
  have hw : ⇑w =ᵐ[volume] (Ioc a b).indicator (⇑u) := MemLp.coeFn_toLp _
  refine ⟨w, fun t hat htb ↦ ?_, ?_⟩
  · rw [prim_sub w hat, prim_sub u hat]
    apply setIntegral_congr_ae measurableSet_Ioc
    filter_upwards [hw] with x hx hxt
    rw [hx, indicator_of_mem (show x ∈ Ioc a b from ⟨hxt.1, hxt.2.trans htb⟩)]
  · rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [hw] with t ht
    by_cases h : t ∈ Ioc a b <;> simp [ht, h]

/-- Given a control `u` in a finite-dimensional real inner product space, a real time `a`, and
`ε > 0`, there is a `b > a` such that for all `t ∈ [a,b]` the increment of the primitive from
`a` to `t` has norm at most `√(t - a) * ε`. -/
public lemma prim_small (u : Control F) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b > a, ∀ t, a ≤ t → t ≤ b → ‖prim u t - prim u a‖ ≤ √(t - a) * ε := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.stronglyMeasurable u).aestronglyMeasurable).mp
    (Lp.memLp u)
  have ht : Tendsto (fun t ↦ ∫ s in a..t, ‖u s‖ ^ 2) (𝓝[>] a) (𝓝 0) := by
    simpa [ContinuousWithinAt] using
      (hi.continuous_primitive a).continuousWithinAt (x := a) (s := Ioi a)
  obtain ⟨b, hab, hb⟩ := (eventually_mem_nhdsWithin.and
    (ht.eventually (gt_mem_nhds (by positivity : 0 < ε ^ 2)))).exists
  obtain ⟨w, hw, he⟩ := local_energy u a b
  rw [intervalIntegral.integral_of_le (le_of_lt hab), ← he] at hb
  refine ⟨b, hab, fun t hat htb ↦ ?_⟩
  rw [← hw t hat htb]
  exact (norm_prim_sub w hat).trans (mul_le_mul_of_nonneg_left
    (by nlinarith [norm_nonneg w]) (sqrt_nonneg _))

/-- Path starting at `x` with velocity correction `u` relative to `v`. -/
@[expose] public def path (x v : F) (u : Control F) (t : ℝ) := x + t • v + prim u t

omit [FiniteDimensional ℝ F] in
/-- For any position `x`, velocity `v`, and square-integrable control `u` in a real inner
product space, `path x v u` is continuous on the real line. -/
@[fun_prop] public lemma continuous_path (x v : F) (u : Control F) :
    Continuous (path x v u) := by unfold path; fun_prop

omit [FiniteDimensional ℝ F] in
/-- For any position `x`, velocity `v`, and square-integrable control `u` in a real inner
product space, the path has value `x` at time zero. -/
@[simp] public lemma path_zero (x v : F) (u : Control F) : path x v u 0 = x := by simp [path]

/-- For any `x`, `v`, and square-integrable control `u` in a finite-dimensional real inner
product space, the difference between `path x v u t` and `t • v` is `o(t)` as `t → +∞`. -/
public lemma path_asymptotic (x v : F) (u : Control F) :
    (fun t ↦ path x v u t - t • v) =o[atTop] fun t ↦ t := by
  have h : prim u =o[atTop] fun t : ℝ ↦ t := by
    rw [isLittleO_iff]
    intro c hc
    filter_upwards [eventually_ge_atTop ((‖u‖ / c) ^ 2), eventually_ge_atTop (0 : ℝ)] with t ht ht'
    refine (norm_prim u ht').trans ?_
    have he := (div_le_iff₀ hc).mp (Real.le_sqrt_of_sq_le ht)
    rw [Real.norm_eq_abs, abs_of_nonneg ht']
    nlinarith [mul_le_mul_of_nonneg_left he (sqrt_nonneg t),
      congrArg (fun z ↦ z * c) (sq_sqrt ht')]
  have he (t : ℝ) : path x v u t - t • v = x + prim u t := by unfold path; abel
  simp_rw [he]
  exact (isLittleO_const_id_atTop x).add h

/-- Tent with base `[a,b]` and vertex `(c,1)` when `a < c < b`. -/
@[expose] public def tent (a c b t : ℝ) : ℝ :=
  max (min c t - a) 0 / (c - a) - max (min b t - c) 0 / (b - c)

/-- For all real `a`, `c`, and `b`, the function `t ↦ tent a c b t` is continuous. -/
@[fun_prop] public lemma continuous_tent (a c b : ℝ) : Continuous (tent a c b) := by
  unfold tent
  fun_prop

variable {a c b t : ℝ}

/-- If `c < b` and `a ≤ t ≤ c`, the tent value at `t` is `(t - a) / (c - a)`, including the case
`a = c` with division by zero defined as zero. -/
public lemma tent_left (hcb : c < b) (ht : t ∈ Icc a c) :
    tent a c b t = (t - a) / (c - a) := by
  rw [tent, min_eq_right ht.2, min_eq_right (ht.2.trans hcb.le),
    max_eq_left (sub_nonneg.mpr ht.1), max_eq_right (sub_nonpos.mpr ht.2), zero_div, sub_zero]

/-- If `a < c < b` and `c ≤ t ≤ b`, the tent value at `t` is `(b - t) / (b - c)`. -/
public lemma tent_right (hac : a < c) (hcb : c < b) (ht : t ∈ Icc c b) :
    tent a c b t = (b - t) / (b - c) := by
  rw [tent, min_eq_left ht.1, min_eq_right ht.2, max_eq_left (sub_nonneg.mpr hac.le),
    max_eq_left (sub_nonneg.mpr ht.1), div_self (sub_ne_zero.mpr hac.ne')]
  field_simp
  ring

/-- If `a < c < b` and `t ∉ (a,b]`, the tent value at `t` is zero. -/
public lemma tent_outside (hac : a < c) (hcb : c < b) (ht : t ∉ Ioc a b) :
    tent a c b t = 0 := by
  rcases le_or_gt t a with h | h
  · rw [tent, min_eq_right (h.trans hac.le), min_eq_right (h.trans (hac.trans hcb).le),
      max_eq_right (sub_nonpos.mpr h), max_eq_right (sub_nonpos.mpr (h.trans hac.le)),
      zero_div, zero_div, sub_self]
  have hb := (lt_of_not_ge fun h' ↦ ht ⟨h, h'⟩).le
  rw [tent, min_eq_left (hcb.le.trans hb), min_eq_left hb, max_eq_left (sub_nonneg.mpr hac.le),
    max_eq_left (sub_nonneg.mpr hcb.le), div_self (sub_ne_zero.mpr hac.ne'),
    div_self (sub_ne_zero.mpr hcb.ne'), sub_self]

/-- For finite-dimensional `F` and `0 ≤ a < c < b`, a piecewise constant velocity perturbation
whose primitive at nonnegative times is `tent a c b t • e`. -/
public def bump (a c b : ℝ) (e : F) : Control F :=
  (c - a)⁻¹ • pulse a c e + (-(b - c)⁻¹) • pulse c b e

private lemma prim_pulse (ha : 0 ≤ a) (ht : 0 ≤ t) (e : F) :
    prim (pulse a c e) t = max (min c t - a) 0 • e := by
  rw [prim, intervalIntegral.integral_of_le ht, pulse,
    setIntegral_indicatorConstLp measurableSet_Ioc, Ioc_inter_Ioc, max_eq_left ha,
    Real.volume_real_Ioc]

/-- For a vector `e` in a finite-dimensional real inner product space, nonnegative `a`, `c`, and
`t`, and arbitrary real `b`, the primitive of `bump a c b e` at `t` equals `tent a c b t • e`.
-/
public lemma prim_bump (ha : 0 ≤ a) (hc : 0 ≤ c) (ht : 0 ≤ t) (e : F) :
    prim (bump a c b e) t = tent a c b t • e := by
  rw [bump, prim_add _ _ ht, prim_smul _ _ ht, prim_smul _ _ ht,
    prim_pulse ha ht, prim_pulse hc ht, tent]
  module

omit [FiniteDimensional ℝ F] in
/-- For `a < c < b` and a vector `e` in a real inner product space, the control norm of
`bump a c b e` is at most `‖e‖` times the sum of the reciprocal square roots of `c - a` and
`b - c`. -/
public lemma norm_bump (hac : a < c) (hcb : c < b) (e : F) :
    ‖bump a c b e‖ ≤ (|(c - a)⁻¹| * √(c - a) + |(b - c)⁻¹| * √(b - c)) * ‖e‖ := by
  unfold bump
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_pulse hac.le, norm_pulse hcb.le, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_neg]
  exact le_of_eq (by ring)

/-- For `a < c < b`, vectors `x`, `v`, `e`, and a control `u` in a finite-dimensional real inner
product space, the inner product of `bump a c b e` with `u` pairs `e` with the chord velocity of
`path x v u` on `[a,c]` minus that on `[c,b]`. -/
public lemma bump_inner (hac : a < c) (hcb : c < b) (x v e : F) (u : Control F) :
    ⟪bump a c b e, u⟫ = ⟪e, (c - a)⁻¹ • (path x v u c - path x v u a) -
      (b - c)⁻¹ • (path x v u b - path x v u c)⟫ := by
  rw [bump, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    pulse_inner u hac.le, pulse_inner u hcb.le, neg_mul, ← sub_eq_add_neg,
    ← real_inner_smul_right, ← real_inner_smul_right, ← inner_sub_right]
  have h (s t : ℝ) (hst : s < t) : (t - s)⁻¹ • (path x v u t - path x v u s) =
      (t - s)⁻¹ • (prim u t - prim u s) + v := by
    rw [show path x v u t - path x v u s = (prim u t - prim u s) + (t - s) • v by
      unfold path; rw [sub_smul]; abel, smul_add, inv_smul_smul₀ (sub_ne_zero.mpr hst.ne')]
  rw [h a c hac, h c b hcb, add_sub_add_right_eq_sub]

end HyperbolicMotions
