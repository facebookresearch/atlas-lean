/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Geometry.Manifold.Lorentzian.Minkowski
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The time-zero slice of Minkowski space is a noncompact Cauchy hypersurface

Positive control for `Lorentzian.Spacetime.IsCauchyHypersurface`: the slice `{x | x₀ = 0}` of
four-dimensional Minkowski space meets every inextendible piecewise smooth future-directed timelike
curve at exactly one parameter value, and it is not compact.

The proof works at every parameter value with right derivatives, so break points need no special
treatment. Along a piecewise smooth future-directed timelike curve `γ` the right velocity `v` at
every `t` has `v₀ > 0` and `‖v‖ ≤ 2 v₀`. The fencing theorem
`image_norm_le_of_norm_deriv_right_le_deriv_boundary'` then gives `‖γ t - γ s‖ ≤ 2 (γ₀ t - γ₀ s)`
for `s ≤ t`, so the time coordinate `γ₀` is monotone, and strictly so. If `γ₀` were bounded above
(below), `γ` would converge as `t → ∞` (`t → -∞`), contradicting inextendibility; so `γ₀` takes
both signs and, by the intermediate value theorem and strict monotonicity, vanishes exactly once.

Counterfactual checks: the plane `{x₀ = x₁ = 0}` and the union of the slices `x₀ = 0` and
`x₀ = 1` are not Cauchy hypersurfaces.
-/

@[expose] public section

open Bundle Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace MathlibExtTest.Geometry.Manifold.Lorentzian.MinkowskiCauchy

open _root_.Lorentzian ContinuousLinearMap
open MathlibExtTest.Geometry.Manifold.Lorentzian.Minkowski

/-- The time-zero slice `{x | x₀ = 0}` of Minkowski space. -/
def slice : Set F := {x | x 0 = 0}

/-- A future-directed timelike vector `v` of Minkowski space has `v₀ > 0` and `‖v‖ ≤ 2 v₀`. -/
lemma futureTimelike_bounds {x : F} {v : F} (h : minkowski.IsFutureTimelike x v) :
    0 < v 0 ∧ ‖v‖ ≤ 2 * v 0 := by
  obtain ⟨h₁, h₂⟩ := h
  change η v v < 0 at h₁
  change η v e₀ < 0 at h₂
  rw [η_symm, η_e₀_left] at h₂
  have h0 : 0 < v 0 := by linarith
  rw [η_apply, real_inner_self_eq_norm_sq] at h₁
  refine ⟨h0, ?_⟩
  nlinarith [norm_nonneg v]

/-- Near every parameter value `t` there is a piece `[t, t + δ]` of the curve without break
points in its interior. -/
lemma exists_piece_right {B : Set ℝ} (hB : ∀ a b : ℝ, (B ∩ Icc a b).Finite) (t : ℝ) :
    ∃ δ > 0, Disjoint (Ioo t (t + δ)) B := by
  set S : Set ℝ := (B ∩ Icc t (t + 1)) \ {t}
  have hS : S.Finite := (hB t (t + 1)).sdiff
  have htS : t ∉ S := fun h ↦ h.2 rfl
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hS.isClosed.isOpen_compl.mem_nhds htS)
  refine ⟨min ε 1, lt_min hε one_pos, Set.disjoint_left.mpr fun u hu huB ↦ ?_⟩
  have hu1 : u < t + ε := hu.2.trans_le (by linarith [min_le_left ε 1])
  have hu2 : u < t + 1 := hu.2.trans_le (by linarith [min_le_right ε 1])
  have hmem : u ∈ S := ⟨⟨huB, hu.1.le, hu2.le⟩, fun h ↦ hu.1.ne' h⟩
  have hdist : u ∈ Metric.ball t ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1]
  exact hball hdist hmem

/-- At every parameter value a piecewise smooth future-directed timelike curve has a right
velocity `v` with `v₀ > 0` and `‖v‖ ≤ 2 v₀`. -/
lemma exists_rightVelocity {γ : ℝ → F} (hγ : minkowski.IsFutureTimelikeCurve γ) (t : ℝ) :
    ∃ v : F, HasDerivWithinAt γ v (Ici t) t ∧ 0 < v 0 ∧ ‖v‖ ≤ 2 * v 0 := by
  obtain ⟨-, B, hB, hpiece⟩ := hγ
  obtain ⟨δ, hδ, hdisj⟩ := exists_piece_right hB t
  have htδ : t < t + δ := by linarith
  obtain ⟨hsmooth, hfut⟩ := hpiece t (t + δ) htδ hdisj
  have ht : t ∈ Icc t (t + δ) := ⟨le_rfl, htδ.le⟩
  have hdiff : DifferentiableWithinAt ℝ γ (Icc t (t + δ)) t :=
    mdifferentiableWithinAt_iff_differentiableWithinAt.mp
      ((hsmooth.mdifferentiableOn (by simp)) t ht)
  set v : F := derivWithin γ (Icc t (t + δ)) t
  have hv : HasDerivWithinAt γ v (Icc t (t + δ)) t := hdiff.hasDerivWithinAt
  have hm : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) γ (Icc t (t + δ)) t
      (ContinuousLinearMap.toSpanSingleton ℝ v) :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.mpr hv.hasFDerivWithinAt
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc t (t + δ)) t :=
    (uniqueDiffOn_Icc htδ t ht).uniqueMDiffWithinAt
  have hf := hfut t ht
  rw [hm.mfderivWithin hu] at hf
  change minkowski.IsFutureTimelike (γ t) ((1 : ℝ) • v) at hf
  rw [one_smul] at hf
  exact ⟨v, hv.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE htδ), futureTimelike_bounds hf⟩

section Curve

variable {γ : ℝ → F} (hγ : minkowski.IsFutureTimelikeCurve γ)

include hγ

/-- **Displacement bound.** Along a piecewise smooth future-directed timelike curve of Minkowski
space, `‖γ t - γ s‖ ≤ 2 (γ₀ t - γ₀ s)` for `s ≤ t`. -/
lemma norm_sub_le_two_mul_time (s t : ℝ) (hst : s ≤ t) :
    ‖γ t - γ s‖ ≤ 2 * (γ t 0 - γ s 0) := by
  choose v hv hv0 hvn using exists_rightVelocity hγ
  have hcont : Continuous γ := hγ.1
  have hproj : Continuous fun q : F ↦ q 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun u ↦ γ u - γ s)
    (f' := v) (B := fun u ↦ 2 * (γ u 0 - γ s 0)) (B' := fun u ↦ 2 * v u 0)
    (by fun_prop) (fun u _ ↦ (hv u).sub_const (γ s)) (by simp)
    ((continuous_const.mul ((hproj.comp hcont).sub continuous_const)).continuousOn)
    (fun u _ ↦ ?_) (fun u _ ↦ hvn u) ⟨hst, le_rfl⟩
  have h0 : HasDerivWithinAt (fun r ↦ γ r 0) (v u 0) (Ici u) u :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.comp_hasDerivWithinAt u (hv u)
  exact (h0.sub_const (γ s 0)).const_mul 2

/-- The time coordinate is monotone along a piecewise smooth future-directed timelike curve. -/
lemma monotone_time : Monotone fun t ↦ γ t 0 := by
  intro s t hst
  have := norm_sub_le_two_mul_time hγ s t hst
  linarith [norm_nonneg (γ t - γ s)]

/-- The time coordinate is strictly monotone along a piecewise smooth future-directed timelike
curve. -/
lemma strictMono_time : StrictMono fun t ↦ γ t 0 := by
  intro s t hst
  by_contra hle
  push Not at hle
  have hconst : ∀ u ∈ Icc s t, γ u 0 = γ s 0 := fun u hu ↦
    le_antisymm ((monotone_time hγ hu.2).trans hle) (monotone_time hγ hu.1)
  obtain ⟨v, hv, hv0, -⟩ := exists_rightVelocity hγ s
  have h1 : HasDerivWithinAt (fun r ↦ γ r 0) (v 0) (Icc s t) s :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.comp_hasDerivWithinAt s hv).mono
      Icc_subset_Ici_self
  have h2 : HasDerivWithinAt (fun r ↦ γ r 0) 0 (Icc s t) s :=
    (hasDerivWithinAt_const s _ (γ s 0)).congr (fun u hu ↦ hconst u hu) rfl
  have := (uniqueDiffOn_Icc hst s ⟨le_rfl, hst.le⟩).eq_deriv _ h1 h2
  linarith

/-- An inextendible piecewise smooth future-directed timelike curve has unbounded-above time
coordinate. -/
lemma time_unbounded_above (hinext : IsInextendibleCurve γ) (M : ℝ) : ∃ t, M < γ t 0 := by
  by_contra hcon
  push Not at hcon
  have hbdd : BddAbove (range fun t ↦ γ t 0) := ⟨M, by rintro _ ⟨t, rfl⟩; exact hcon t⟩
  have hlim := tendsto_atTop_ciSup (monotone_time hγ) hbdd
  set L := ⨆ t, γ t 0
  have hcauchy : CauchySeq γ := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hNL : γ N 0 ≤ L := le_ciSup hbdd N
    have hnL : γ n 0 ≤ L := le_ciSup hbdd n
    have hd := hN N le_rfl
    rw [Real.dist_eq, abs_lt] at hd
    rw [dist_eq_norm]
    have := norm_sub_le_two_mul_time hγ N n hn
    linarith
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact hinext.1 ⟨p, hp⟩

/-- An inextendible piecewise smooth future-directed timelike curve has unbounded-below time
coordinate. -/
lemma time_unbounded_below (hinext : IsInextendibleCurve γ) (m : ℝ) : ∃ t, γ t 0 < m := by
  by_contra hcon
  push Not at hcon
  set g : ℝ → ℝ := fun n ↦ γ (-n) 0
  have hanti : Antitone g := fun a b hab ↦ monotone_time hγ (neg_le_neg hab)
  have hbdd : BddBelow (range g) := ⟨m, by rintro _ ⟨t, rfl⟩; exact hcon (-t)⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  set L := ⨅ n, g n
  have hcauchy : CauchySeq fun n : ℝ ↦ γ (-n) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hNL : L ≤ g N := ciInf_le hbdd N
    have hnL : L ≤ g n := ciInf_le hbdd n
    have hd := hN N le_rfl
    rw [Real.dist_eq, abs_lt] at hd
    rw [dist_comm, dist_eq_norm]
    have := norm_sub_le_two_mul_time hγ (-n) (-N) (neg_le_neg hn)
    simp only [g] at hNL hnL hd
    linarith
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine hinext.2 ⟨p, ?_⟩
  have := hp.comp tendsto_neg_atBot_atTop
  simpa [Function.comp_def] using this

end Curve

/-- **The time-zero slice of Minkowski space is a Cauchy hypersurface:** every inextendible
piecewise smooth future-directed timelike curve meets it at exactly one parameter value. -/
theorem minkowski_isCauchyHypersurface_slice : minkowski.IsCauchyHypersurface slice := by
  intro γ hγ hinext
  obtain ⟨a, ha⟩ := time_unbounded_below hγ hinext 0
  obtain ⟨b, hb⟩ := time_unbounded_above hγ hinext 0
  have hab : a ≤ b := (strictMono_time hγ).le_iff_le.mp (by linarith)
  have hcont : Continuous fun t ↦ γ t 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.comp hγ.1
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨ha.le, hb.le⟩
  exact ⟨t, ht, fun t' ht' ↦ (strictMono_time hγ).injective (ht'.trans ht.symm)⟩

/-- **The time-zero slice of Minkowski space is not compact.** -/
theorem not_isCompact_slice : ¬ IsCompact slice := by
  intro h
  obtain ⟨R, hR⟩ := (h.image (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous).bddAbove
  have hmem : (R + 1) • e₁ ∈ slice := by
    change ((R + 1) • e₁ : F) 0 = 0
    simp [e₁]
  have hle := hR ⟨(R + 1) • e₁, hmem, rfl⟩
  simp [e₁] at hle
  linarith

/-- The time-zero slice is a noncompact Cauchy hypersurface of Minkowski space. -/
theorem minkowski_isCauchyHypersurface_slice_and_not_isCompact :
    minkowski.IsCauchyHypersurface slice ∧ ¬ IsCompact slice :=
  ⟨minkowski_isCauchyHypersurface_slice, not_isCompact_slice⟩

/-- Counterfactual: the plane `{x₀ = x₁ = 0}` is not a Cauchy hypersurface, since the timelike
line through `∂₁` misses it. -/
theorem not_minkowski_isCauchyHypersurface_plane :
    ¬ minkowski.IsCauchyHypersurface {x : F | x 0 = 0 ∧ x 1 = 0} := by
  intro h
  obtain ⟨t, ht, -⟩ := h _ (isFutureTimelikeCurve_timeLine e₁) (isInextendibleCurve_timeLine e₁)
  have := ht.2
  simp [e₀, e₁] at this

/-- Counterfactual: the union of the slices `x₀ = 0` and `x₀ = 1` is not a Cauchy hypersurface,
since the timelike line through the origin meets it twice. -/
theorem not_minkowski_isCauchyHypersurface_twoSlices :
    ¬ minkowski.IsCauchyHypersurface {x : F | x 0 = 0 ∨ x 0 = 1} := by
  intro h
  obtain ⟨t, -, huniq⟩ := h _ (isFutureTimelikeCurve_timeLine 0) (isInextendibleCurve_timeLine 0)
  have h0 := huniq 0 (Or.inl (by simp))
  have h1 := huniq 1 (Or.inr (by simp [e₀]))
  linarith

end MathlibExtTest.Geometry.Manifold.Lorentzian.MinkowskiCauchy
