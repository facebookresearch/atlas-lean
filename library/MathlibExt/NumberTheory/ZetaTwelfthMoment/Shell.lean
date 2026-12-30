/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dyadic pieces of the logarithmic phase

For a positive difference `h` between two indices, the natural variable is `x = n / h`.
On a shell `x = X u` the logarithm of the ratio of the indices is `log (1 + l / u)`
with `l = 1 / X`. Its quotient by `l` extends smoothly to `l = 0` using the divided
difference of the logarithm at `1`.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMoment

open Set Filter Complex
open scoped SchwartzMap ContDiff Topology Real

/-- The smooth cutoff with inner radius one and outer radius two centered at the origin. -/
@[expose] public def cutoff : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- The cutoff equals one for `|u| ≤ 1`, by `ContDiffBump.one_of_mem_closedBall`. -/
public lemma cutoff_one {u : ℝ} (hu : |u| ≤ 1) : cutoff u = 1 := by
  apply cutoff.one_of_mem_closedBall
  simpa [Metric.mem_closedBall, Real.dist_eq, cutoff] using hu

/-- The cutoff vanishes for `|u| ≥ 2`, by `ContDiffBump.zero_of_le_dist`. -/
public lemma cutoff_zero {u : ℝ} (hu : 2 ≤ |u|) : cutoff u = 0 := by
  apply cutoff.zero_of_le_dist
  simpa [Real.dist_eq, cutoff] using hu

/-- A single dyadic difference, extended by zero on the negative half-line. -/
@[expose] public def band (u : ℝ) : ℝ := if 0 < u then cutoff (u / 2) - cutoff u else 0

private lemma band_zero {u : ℝ} (hu : u ≤ 1 ∨ 4 ≤ u) : band u = 0 := by
  unfold band
  split_ifs with h
  · rcases hu with h' | h'
    · rw [cutoff_one (by rw [abs_of_pos (by positivity)]; linarith),
        cutoff_one (by rwa [abs_of_pos h]), sub_self]
    · rw [cutoff_zero (by rw [abs_of_pos (by positivity)]; linarith),
        cutoff_zero (by rw [abs_of_pos h]; linarith), sub_self]
  · rfl

private lemma band_smooth : ContDiff ℝ ∞ band := by
  rw [contDiff_iff_contDiffAt]
  intro u
  rcases lt_or_ge u 1 with h | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with v hv using band_zero (Or.inl hv.le)
  · have hc : ContDiff ℝ ∞ ⇑cutoff := cutoff.contDiff
    refine ((hc.comp (contDiff_id.div_const 2)).sub hc).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (zero_lt_one.trans_le h)] with v hv using ite_eq_left hv

/-- The scaled logarithm on the shell, including its limiting value at zero scale. -/
@[expose] public def logRatio (l u : ℝ) : ℝ := dslope Real.log 1 (1 + l / u) / u

/-- For `l > 0` and `u > 0`, the scaled logarithm equals `log (1 + l/u) / l`. -/
public lemma logRatio_eq {l u : ℝ} (hl : 0 < l) (hu : 0 < u) :
    logRatio l u = Real.log (1 + l / u) / l := by
  rw [logRatio, dslope_of_ne _ (show 1 + l / u ≠ 1 by have := div_pos hl hu; linarith),
    slope_def_field, Real.log_one, add_sub_cancel_left, sub_zero]
  field_simp

private lemma logRatio_smooth {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {l u : P → ℝ} {p : P} (hl : ContDiffAt ℝ ∞ l p) (hu : ContDiffAt ℝ ∞ u p)
    (hl0 : 0 ≤ l p) (hu0 : 0 < u p) :
    ContDiffAt ℝ ∞ (fun q ↦ logRatio (l q) (u q)) p := by
  have hs : ContDiffAt ℝ ∞ (dslope Real.log 1) (1 + l p / u p) :=
    ((analyticAt_log (by positivity)).dslope 1).contDiffAt
  exact (hs.comp p (f := fun q ↦ 1 + l q / u q)
    (contDiffAt_const.add (hl.div hu hu0.ne'))).div hu hu0.ne'

/-- For `l > 0`, the derivative of `logRatio l` at `u > 0` is `-1 / (u (u + l))`. -/
public lemma hasDerivAt_logRatio {l u : ℝ} (hl : 0 < l) (hu : 0 < u) :
    HasDerivAt (logRatio l) (-1 / (u * (u + l))) u := by
  have hh := (((hasDerivAt_const u l).div (hasDerivAt_id' u) hu.ne').const_add 1).log
    (show 1 + l / u ≠ 0 by positivity)
  have he : logRatio l =ᶠ[𝓝 u] fun v ↦ Real.log (1 + l / v) / l := by
    filter_upwards [lt_mem_nhds hu] with v hv using logRatio_eq hl hv
  refine HasDerivAt.congr_of_eventuallyEq ?_ he
  convert hh.div_const l using 1
  simp only [Pi.div_apply]
  field_simp
  ring

/-- Amplitude after rescaling to a fixed interval. Here `l = 1 / X`, `z = G / X` and
`d = h X / (32 T)`. At `d = 0` neither of the two index cutoffs is active. -/
@[expose] public def weight (A : 𝓢(ℝ, ℂ)) (l z d u : ℝ) : ℂ :=
  (band u * cutoff (d * u) * cutoff (d * (u + l)) / Real.sqrt (u * (u + l)) : ℝ) •
    A (z * logRatio l u / (2 * π))

/-- For any Schwartz function `A` and real parameters `l, z, d`, the amplitude vanishes
when `u ≤ 1` or `u ≥ 4`. -/
public lemma weight_zero (A : 𝓢(ℝ, ℂ)) (l z d : ℝ) {u : ℝ} (hu : u ≤ 1 ∨ 4 ≤ u) :
    weight A l z d u = 0 := by simp [weight, band_zero hu]

/-- For any Schwartz function `A`, if the real parameters `l, z, d, u` are smooth at
`p` in a real normed space with `l p ≥ 0` and `u p > 0`, the resulting amplitude is smooth
at `p`. -/
public lemma weight_smooth {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (A : 𝓢(ℝ, ℂ)) {l z d u : P → ℝ} {p : P}
    (hl : ContDiffAt ℝ ∞ l p) (hz : ContDiffAt ℝ ∞ z p)
    (hd : ContDiffAt ℝ ∞ d p) (hu : ContDiffAt ℝ ∞ u p)
    (hl0 : 0 ≤ l p) (hu0 : 0 < u p) :
    ContDiffAt ℝ ∞ (fun q ↦ weight A (l q) (z q) (d q) (u q)) p := by
  have hq : 0 < u p * (u p + l p) := by positivity
  have hc : ContDiff ℝ ∞ ⇑cutoff := cutoff.contDiff
  have hr := logRatio_smooth hl hu hl0 hu0
  have hv := ((band_smooth.contDiffAt.comp p hu).mul (hc.contDiffAt.comp p (hd.mul hu))).mul
    (hc.contDiffAt.comp p (hd.mul (hu.add hl)))
  exact (hv.div ((hu.mul (hu.add hl)).sqrt hq.ne') (Real.sqrt_pos.mpr hq).ne').smul
    ((A.smooth ⊤).contDiffAt.comp p ((hz.mul hr).div_const _))

/-- A shell in the original variable, including its normalization `1 / X`. -/
@[expose] public def piece (A : 𝓢(ℝ, ℂ)) (X G d t x : ℝ) : ℂ :=
  (X⁻¹ : ℝ) • (weight A X⁻¹ (G / X) d (x / X) *
    cexp (↑(t / X * logRatio X⁻¹ (x / X)) * I))

/-- For a Schwartz function `A` and `X > 0`, the shell piece vanishes at `x ≤ X` or
`x ≥ 4X` for all real `G, d, t`. -/
public lemma piece_zero (A : 𝓢(ℝ, ℂ)) {X : ℝ} (hX : 0 < X) (G d t : ℝ) {x : ℝ}
    (hx : x ≤ X ∨ 4 * X ≤ x) : piece A X G d t x = 0 := by
  have he : x / X ≤ 1 ∨ 4 ≤ x / X := by
    simpa [div_le_iff₀ hX, le_div_iff₀ hX] using hx
  simp [piece, weight_zero A _ _ _ he]

/-- For a Schwartz function `A`, `X > 0` and all real `G, d, t`, the shell piece
`piece A X G d t` is smooth on the real line. -/
public lemma piece_smooth (A : 𝓢(ℝ, ℂ)) {X : ℝ} (hX : 0 < X) (G d t : ℝ) :
    ContDiff ℝ ∞ (piece A X G d t) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_or_ge x X with h | h
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with v hv using piece_zero A hX G d t (Or.inl hv.le)
  have hx := hX.trans_le h
  have hu : ContDiffAt ℝ ∞ (fun v : ℝ ↦ v / X) x := by fun_prop
  have ha := weight_smooth A (l := fun _ ↦ X⁻¹) (z := fun _ ↦ G / X) (d := fun _ ↦ d)
    contDiffAt_const contDiffAt_const contDiffAt_const hu (by positivity) (div_pos hx hX)
  have hr := logRatio_smooth (l := fun _ ↦ X⁻¹) contDiffAt_const hu
    (by positivity) (div_pos hx hX)
  unfold piece
  have he := Complex.ofRealCLM.contDiff.contDiffAt.comp x
    ((contDiffAt_const (c := t / X)).mul hr)
  exact (contDiffAt_const (c := X⁻¹)).smul (ha.mul (he.mul (contDiffAt_const (c := I))).cexp)

/-- For `X > 0`, a Schwartz function `A` and real `G, d, t`, the function `piece A X G d t`
as a Schwartz function supported in `[X,4X]`. -/
@[expose] public def shell (A : 𝓢(ℝ, ℂ)) {X : ℝ} (hX : 0 < X) (G d t : ℝ) : 𝓢(ℝ, ℂ) :=
  HasCompactSupport.toSchwartzMap (f := piece A X G d t)
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := X) (b := 4 * X)) (by
      intro x hx
      exact ⟨le_of_not_gt fun h ↦ hx (piece_zero A hX G d t (Or.inl h.le)),
        le_of_not_gt fun h ↦ hx (piece_zero A hX G d t (Or.inr h.le))⟩))
    (piece_smooth A hX G d t)

end MetaMathlibExt.ZetaTwelfthMoment
