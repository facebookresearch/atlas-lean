/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.RudinHInfinityArcLimitsFatouObstructionHolds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for limits along rotated non-tangential arcs

`MathlibExtTest.Analysis.RudinHInfinityArcLimitsFatouObstructionHolds.radial_segment_limit`
applies `MathlibExt.Analysis.RudinHInfinityArcLimitsWanted.fatouObstruction_holds` to the segment
from `1` to `1 / 2` and an arbitrary bounded analytic function on the open unit disc.
The private helper
`MathlibExtTest.Analysis.RudinHInfinityArcLimitsFatouObstructionHolds.segment_isNonTangentialArc`
verifies the arc hypotheses for this segment.

`MathlibExtTest.Analysis.RudinHInfinityArcLimitsFatouObstructionHolds.slanted_segment_limit`
applies the same theorem to the segment from `1` to `(1 + I) / 2`, with Stolz constant `4`.
The private helpers
`MathlibExtTest.Analysis.RudinHInfinityArcLimitsFatouObstructionHolds.slanted_segment_bounds` and
`MathlibExtTest.Analysis.RudinHInfinityArcLimitsFatouObstructionHolds.slanted_isNonTangentialArc`
verify its geometric bounds and arc hypotheses.

## Main results

* `MathlibExtTest.Analysis.RudinHInfinityArcLimitsFatouObstructionHolds.radial_segment_limit`:
  existence of a limit along a rotation of a non-degenerate radial segment.
* `MathlibExtTest.Analysis.RudinHInfinityArcLimitsFatouObstructionHolds.slanted_segment_limit`:
  existence of a limit along a rotation of a non-radial segment.

## References

W. K. Hayman and E. F. Lingham, *Research Problems in Function Theory*, Fiftieth Anniversary
Edition (2019), arXiv:1809.07200v2, Problem 5.76 and Update 5.76, p. 112; the limit statement is
derived from the remark in Update 5.76. E. F. Collingwood and A. J. Lohwater, *The Theory of Cluster
Sets*, Cambridge Univ. Press (1966), p. 21, as cited there.
-/

open Topology
open MathlibExt.Analysis.RudinHInfinityArcLimitsWanted

namespace MathlibExtTest.Analysis.RudinHInfinityArcLimitsFatouObstructionHolds

private theorem segment_isNonTangentialArc :
    IsNonTangentialArc (Complex.ofReal '' Set.Icc (1 / 2 : ℝ) 1) := by
  refine ⟨⟨1, by norm_num, by simp⟩, ⟨(1 / 2 : ℂ), ?_, by norm_num⟩, ?_,
    isCompact_Icc.image Complex.continuous_ofReal,
    (isConnected_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1)).image _
      Complex.continuous_ofReal.continuousOn, ?_, 1, zero_lt_one, ?_⟩
  · exact ⟨1 / 2, by norm_num, by norm_num⟩
  · rintro z ⟨⟨r, hr, rfl⟩, hne⟩
    have hr0 : 0 ≤ r := by linarith [hr.1]
    have hrne : r ≠ 1 := by
      intro h
      apply hne
      simp [h]
    simpa [Metric.mem_ball, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
      using lt_of_le_of_ne hr.2 hrne
  · let param : ContinuousMap (Set.Icc (0 : ℝ) 1) ℂ :=
      ⟨fun t => Complex.ofReal (1 - (t : ℝ) / 2),
        Complex.continuous_ofReal.comp
          (continuous_const.sub (continuous_subtype_val.div_const 2))⟩
    refine ⟨param, ?_, ?_, ?_⟩
    · intro a b hab
      apply Subtype.ext
      have h : 1 - (a : ℝ) / 2 = 1 - (b : ℝ) / 2 := Complex.ofReal_injective hab
      linarith
    · ext z
      constructor
      · rintro ⟨t, rfl⟩
        refine ⟨1 - (t : ℝ) / 2, ?_, rfl⟩
        constructor <;> linarith [t.property.1, t.property.2]
      · rintro ⟨r, hr, rfl⟩
        refine ⟨⟨2 * (1 - r), ?_⟩, ?_⟩
        · constructor <;> linarith [hr.1, hr.2]
        · change Complex.ofReal (1 - 2 * (1 - r) / 2) = Complex.ofReal r
          congr 1
          linarith
    · change Complex.ofReal (1 - (0 : ℝ) / 2) = 1
      norm_num
  · rintro z ⟨r, hr, rfl⟩
    have hr0 : 0 ≤ r := by linarith [hr.1]
    have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr.2
    have hn : ‖(1 : ℂ) - (r : ℂ)‖ = 1 - r := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg h1r]
    simp only [hn, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0, one_mul, le_refl]

/-- `MathlibExtTest.Analysis.RudinHInfinityArcLimitsFatouObstructionHolds.radial_segment_limit`
retains both the analyticity and boundedness hypotheses for the radial segment `[1 / 2, 1]`. -/
public theorem radial_segment_limit (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hbound : ∃ M : ℝ, ∀ z ∈ Metric.ball 0 1, ‖g z‖ ≤ M) :
    ∃ θ : ℝ, ∃ l : ℂ, Filter.Tendsto g
      (𝓝[rotateSet (Complex.ofReal '' Set.Icc (1 / 2 : ℝ) 1) θ \
        {Complex.exp (θ * Complex.I)}] (Complex.exp (θ * Complex.I))) (𝓝 l) := by
  exact fatouObstruction_holds _ segment_isNonTangentialArc g ⟨hg, hbound⟩

private theorem slanted_segment_bounds (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖1 - (t : ℂ) * (1 - Complex.I) / 2‖ ≤ 1 - t / 4 ∧
      ‖(1 : ℂ) - (1 - (t : ℂ) * (1 - Complex.I) / 2)‖ ≤ t := by
  let z : ℂ := 1 - (t : ℂ) * (1 - Complex.I) / 2
  have hre : z.re = 1 - t / 2 := by simp [z]
  have him : z.im = t / 2 := by
    simp [z]
    ring
  have hsq : ‖z‖ ^ 2 = 1 - t + t ^ 2 / 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    ring
  have hdist : ‖(1 : ℂ) - z‖ ^ 2 = t ^ 2 / 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hre, him]
    ring
  have ht2 : t ^ 2 ≤ t := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  constructor
  · change ‖z‖ ≤ 1 - t / 4
    nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - (1 - t / 4))]
  · change ‖(1 : ℂ) - z‖ ≤ t
    nlinarith [norm_nonneg ((1 : ℂ) - z)]

private theorem slanted_isNonTangentialArc :
    IsNonTangentialArc
      ((fun t : ℝ => 1 - (t : ℂ) * (1 - Complex.I) / 2) '' Set.Icc (0 : ℝ) 1) := by
  let f : ℝ → ℂ := fun t => 1 - (t : ℂ) * (1 - Complex.I) / 2
  have hf : Continuous f :=
    continuous_const.sub ((Complex.continuous_ofReal.mul_const _).div_const _)
  refine ⟨⟨0, by norm_num, by simp⟩, ⟨f 1, ⟨1, by norm_num, rfl⟩, ?_⟩, ?_,
    isCompact_Icc.image hf, (isConnected_Icc zero_le_one).image _ hf.continuousOn,
    ?_, 4, by norm_num, ?_⟩
  · intro he
    have h := congrArg Complex.im he
    norm_num [f, Complex.div_im] at h
  · rintro z ⟨⟨t, ht, rfl⟩, hne⟩
    have ht0 : 0 < t := lt_of_le_of_ne ht.1 (by
      intro he
      apply hne
      simp [← he])
    have hb := (slanted_segment_bounds t ht).1
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  · let param : ContinuousMap (Set.Icc (0 : ℝ) 1) ℂ :=
      ⟨fun t => f t, hf.comp continuous_subtype_val⟩
    refine ⟨param, ?_, ?_, ?_⟩
    · intro a b hab
      apply Subtype.ext
      have h := congrArg Complex.im hab
      change (f a).im = (f b).im at h
      simp only [f, Complex.sub_im, Complex.one_im, Complex.div_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
        Complex.one_re, Complex.I_re, Complex.I_im] at h
      norm_num at h
      linarith
    · ext z
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨t, t.property, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨t, ht⟩, rfl⟩
    · change f 0 = 1
      simp [f]
  · rintro z ⟨t, ht, rfl⟩
    obtain ⟨hn, hd⟩ := slanted_segment_bounds t ht
    linarith

/-- `MathlibExtTest.Analysis.RudinHInfinityArcLimitsFatouObstructionHolds.slanted_segment_limit`
retains analyticity and boundedness for the non-radial segment from `1` to `(1 + I) / 2`. -/
public theorem slanted_segment_limit (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hbound : ∃ M : ℝ, ∀ z ∈ Metric.ball 0 1, ‖g z‖ ≤ M) :
    ∃ θ : ℝ, ∃ l : ℂ, Filter.Tendsto g
      (𝓝[rotateSet
        ((fun t : ℝ => 1 - (t : ℂ) * (1 - Complex.I) / 2) '' Set.Icc (0 : ℝ) 1) θ \
          {Complex.exp (θ * Complex.I)}] (Complex.exp (θ * Complex.I))) (𝓝 l) := by
  exact fatouObstruction_holds _ slanted_isNonTangentialArc g ⟨hg, hbound⟩

end MathlibExtTest.Analysis.RudinHInfinityArcLimitsFatouObstructionHolds
