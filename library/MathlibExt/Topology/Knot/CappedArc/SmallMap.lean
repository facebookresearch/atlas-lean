/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Knot.EuclideanLink
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Small ambient displacements

Multiply a compactly supported smooth field by a bump in time. A small multiple
of the resulting displacement of space-time has derivative norm at most one half.
The perturbed identity has a smooth global inverse that also preserves time.
-/

public section

namespace MathlibExt.Topology.Knot.CappedArc

open MathlibExt.Geometry.Euclidean.Ropelength
open MathlibExt.Topology.Knot.Euclidean
open Set Filter _root_.Topology
open scoped ContDiff
open scoped NNReal

private theorem smallInverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] (v : E → E) (hv : ContDiff ℝ ∞ v)
    (bound : ∀ x, ‖fderiv ℝ v x‖₊ ≤ (1 / 2 : ℝ≥0)) :
    ∃ g : E → E, ContDiff ℝ ∞ g ∧ (∀ x, g (x + v x) = x) ∧ ∀ x, g x + v (g x) = x := by
  let F : E → E := fun x => x + v x
  have hF : ContDiff ℝ ∞ F := contDiff_id.add hv
  have dv := hv.differentiable (by norm_num)
  have hl := lipschitzWith_of_nnNorm_fderiv_le dv bound
  let e := ContinuousLinearEquiv.refl ℝ E
  have ha : ApproximatesLinearOn F (e : E →L[ℝ] E) univ (1 / 2) := by
    intro x _ y _
    change ‖(x + v x) - (y + v y) - (x - y)‖ ≤ _
    rw [show x + v x - (y + v y) - (x - y) = v x - v y by abel]
    simpa only [dist_eq_norm] using hl.dist_le_mul x y
  let h := ha.toHomeomorph F (Or.inr (by norm_num [e]))
  refine ⟨h.symm, contDiff_iff_contDiffAt.mpr fun x => ?_, h.symm_apply_apply, h.apply_symm_apply⟩
  let D := fderiv ℝ v (h.symm x)
  have hd : ‖-D‖ < 1 := by
    rw [norm_neg]
    exact_mod_cast (bound (h.symm x)).trans_lt (by norm_num : (1 / 2 : ℝ≥0) < 1)
  let A := ContinuousLinearEquiv.ofUnit (Units.oneSub (-D) hd)
  have he : HasFDerivAt F (A : E →L[ℝ] E) (h.symm x) := by
    change HasFDerivAt F (1 - -D) _
    rw [sub_neg_eq_add]
    exact (hasFDerivAt_id (𝕜 := ℝ) (h.symm x)).add (dv _).hasFDerivAt
  exact h.toOpenPartialHomeomorph.contDiffAt_symm (mem_univ x) he hF.contDiffAt

/-- For a smooth compactly supported vector field `U` on Euclidean three-space and
every sufficiently small real `s`, some smooth ambient isotopy has time-one map
`x ↦ x + s • U x`. -/
theorem eventually_isotopy {U : R3 → R3} (hu : ContDiff ℝ ∞ U) (hk : HasCompactSupport U) :
    ∀ᶠ s : ℝ in 𝓝 0, ∃ h : AmbientIsotopy, ∀ x, h.H 1 x = x + s • U x := by
  let θ : ContDiffBump (1 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have h₀ : θ 0 = 0 := θ.zero_of_le_dist (by norm_num [θ, Real.dist_eq])
  have h₁ : θ 1 = 1 := θ.one_of_mem_closedBall (Metric.mem_closedBall_self θ.rIn_pos.le)
  let V := fun p : ℝ × R3 => ((0 : ℝ), θ p.1 • U p.2)
  have hv : ContDiff ℝ ∞ V :=
    contDiff_const.prodMk ((θ.contDiff.comp contDiff_fst).smul (hu.comp contDiff_snd))
  have hc : HasCompactSupport V := by
    refine HasCompactSupport.intro (θ.hasCompactSupport.prod hk) ?_
    intro p hp
    by_cases ht : θ p.1 = 0
    · simp [V, ht]
    have hx : U p.2 = 0 := by
      by_contra hx
      exact hp ⟨subset_tsupport _ ht, subset_tsupport _ hx⟩
    simp [V, hx]
  obtain ⟨C, hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (hv.continuous_fderiv (by norm_num))
  have ev : ∀ᶠ s : ℝ in 𝓝 0, ‖s‖ * C < 1 / 2 :=
    (continuousAt_id.norm.mul_const C).eventually (gt_mem_nhds (by norm_num))
  filter_upwards [ev] with s hs
  let D := fun t x => s • θ t • U x
  have small (p) : ‖fderiv ℝ (s • V) p‖₊ ≤ (1 / 2 : ℝ≥0) := by
    rw [fderiv_const_smul (hv.differentiable (by norm_num) p)]
    have h : ‖s • fderiv ℝ V p‖ ≤ 1 / 2 := by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (hC p) (norm_nonneg _)).trans hs.le
    exact_mod_cast h
  obtain ⟨g, hg, hL, hR⟩ := smallInverse (s • V) (contDiff_const.smul hv) small
  have hl (t : ℝ) (x : R3) : (g (t, x + D t x)).2 = x := by
    simpa [V, D] using congrArg Prod.snd (hL (t, x))
  have hr (t : ℝ) (x : R3) : (g (t, x)).2 + D t (g (t, x)).2 = x := by
    have h : (g (t, x)).1 = t := by simpa [V] using congrArg Prod.fst (hR (t, x))
    simpa [V, D, h] using congrArg Prod.snd (hR (t, x))
  have hD : ContDiff ℝ ∞ (Function.uncurry D) :=
    contDiff_snd.comp (show ContDiff ℝ ∞ (s • V) from contDiff_const.smul hv)
  refine ⟨⟨fun t x => x + D t x, fun t x => (g (t, x)).2, contDiff_snd.add hD,
    contDiff_snd.comp hg, hl, hr, ?_⟩, ?_⟩
  · funext x
    simp [D, h₀]
  · intro x
    change x + D 1 x = _
    simp [D, h₁]

end MathlibExt.Topology.Knot.CappedArc
