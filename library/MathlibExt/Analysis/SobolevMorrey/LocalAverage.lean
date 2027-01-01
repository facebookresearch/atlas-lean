/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.PoissonDirichlet
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Topology.MetricSpace.Thickening

/-! # Smooth local approximation of a bounded weak partial derivative

Use the same nonnegative bump for the function and its partial. The convolution of the
partial is globally bounded and need only agree with the differentiated convolution on
the fixed compact set where the two will be tested.
-/

namespace MathlibExt.Analysis.PDE.EllipticRegularityWanted

open MeasureTheory Filter Set Metric ContinuousLinearMap
open scoped Topology ContDiff Convolution
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

noncomputable section

variable {n : ℕ} {Ω K : Set (E n)} {i : Fin n} {u v : E n → ℝ} {M D : ℝ}

private def moll (Ω : Set (E n)) (b : ContDiffBump (0 : E n)) (u : E n → ℝ) : E n → ℝ :=
  Ω.indicator u ⋆[lsmul ℝ ℝ] b.normed volume

private lemma moll_eq (hΩ : IsOpen Ω) (b : ContDiffBump (0 : E n)) (u : E n → ℝ) (x : E n) :
    moll Ω b u x = ∫ y in Ω, u y * b.normed volume (x - y) := by
  rw [moll, convolution_def, ← integral_indicator hΩ.measurableSet]
  simp only [indicator_mul_left, lsmul_apply, smul_eq_mul]

private lemma moll_bound (hΩ : IsOpen Ω) (b : ContDiffBump (0 : E n)) (hM : 0 ≤ M)
    (hu : ∀ᵐ y ∂volume.restrict Ω, |u y| ≤ M) (x : E n) : |moll Ω b u x| ≤ M := by
  rw [moll, convolution_def, ← Real.norm_eq_abs]
  have hb : Integrable (b.normed volume) volume := b.integrable_normed
  refine (norm_integral_le_of_norm_le ((hb.comp_sub_left x).const_mul M) ?_).trans ?_
  · filter_upwards [(ae_restrict_iff' hΩ.measurableSet).mp hu] with y hy
    have he : |Ω.indicator u y| ≤ M := by
      by_cases h : y ∈ Ω
      · simpa only [indicator_of_mem h] using hy h
      · simpa only [indicator_of_notMem h, abs_zero] using hM
    rw [lsmul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (b.nonneg_normed _)]
    exact mul_le_mul_of_nonneg_right he (b.nonneg_normed _)
  · rw [integral_const_mul, integral_sub_left_eq_self, b.integral_normed, mul_one]

private lemma moll_partial (hΩ : IsOpen Ω) (hu : IntegrableOn u Ω)
    (hw : IsWeakPartialDerivOn Ω i u v) (b : ContDiffBump (0 : E n))
    {x : E n} (hx : closedBall x b.rOut ⊆ Ω) :
    partialDeriv i (moll Ω b u) x = moll Ω b v x := by
  let f := b.normed volume
  have hf : ContDiff ℝ ∞ f := b.contDiff_normed
  have hc : HasCompactSupport f := b.hasCompactSupport_normed
  have ht : IsTestFunctionOn Ω (fun y => f (x - y)) := by
    refine ⟨hf.comp (contDiff_const.sub contDiff_id), hc.comp_homeomorph (Homeomorph.subLeft x), ?_⟩
    intro y hy
    have h : x - y ∈ tsupport f := tsupport_comp_subset_preimage f (f := fun z => x - z)
      (continuous_const.sub continuous_id) hy
    rw [show tsupport f = _ from b.tsupport_normed_eq, mem_closedBall, dist_zero_right] at h
    exact hx (by rwa [mem_closedBall, dist_eq_norm_sub'])
  have hd : partialDeriv i (fun y => f (x - y)) = fun y => -partialDeriv i f (x - y) := by
    funext y
    have hs : HasFDerivAt (fun z => x - z) (-ContinuousLinearMap.id ℝ (E n)) y :=
      ((hasFDerivAt_const x y).fun_sub (hasFDerivAt_id y)).congr_fderiv (zero_sub _)
    have he := ((hf.differentiable (by simp) (x - y)).hasFDerivAt.comp y hs).fderiv
    change fderiv ℝ (f ∘ (fun z => x - z)) y _ = _
    rw [he]
    simp [partialDeriv]
  have h := hw _ ht
  simp only [hd, mul_neg, integral_neg, neg_inj] at h
  have hl := (hu.integrable_indicator hΩ.measurableSet).locallyIntegrable
  rw [moll_eq hΩ, partialDeriv, moll, (hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hl
    (hf.of_le (by simp)) x).fderiv, convolution_precompR_apply _ hl (hc.fderiv ℝ)
      (hf.continuous_fderiv (by simp)), convolution_def]
  refine Eq.trans ?_ h
  rw [← integral_indicator hΩ.measurableSet]
  simp only [indicator_mul_left, lsmul_apply, smul_eq_mul, partialDeriv]

private lemma moll_tendsto (hΩ : IsOpen Ω) (hu : IntegrableOn u Ω)
    {b : ℕ → ContDiffBump (0 : E n)} (hb : Tendsto (fun j => (b j).rOut) atTop (𝓝 0))
    (hr : ∀ j, (b j).rOut ≤ 2 * (b j).rIn) :
    ∀ᵐ x ∂volume.restrict Ω, Tendsto (fun j => moll Ω (b j) u x) atTop (𝓝 (u x)) := by
  have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hb
    (Eventually.of_forall hr) (hu.integrable_indicator hΩ.measurableSet).locallyIntegrable
  filter_upwards [ae_restrict_of_ae h, ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
  rw [indicator_of_mem hxΩ] at hx
  refine hx.congr fun j => ?_
  rw [convolution_eq_swap, moll, convolution_def]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

/-- On an open set, an integrable function and its integrable weak partial, bounded
almost everywhere by `M ≥ 0` and `D ≥ 0`, have smooth approximants with these same
bounds everywhere and almost-everywhere convergence on the set. On a prescribed compact
subset the approximants of the partial are the corresponding classical partials. -/
public theorem IsWeakPartialDerivOn.smooth_approx (hw : IsWeakPartialDerivOn Ω i u v)
    (hΩ : IsOpen Ω) (hk : IsCompact K) (hs : K ⊆ Ω) (hu : IntegrableOn u Ω)
    (hv : IntegrableOn v Ω) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (h₁ : ∀ᵐ y ∂volume.restrict Ω, |u y| ≤ M) (h₂ : ∀ᵐ y ∂volume.restrict Ω, |v y| ≤ D) :
    ∃ a b : ℕ → E n → ℝ, (∀ j, ContDiff ℝ ∞ (a j) ∧ ContDiff ℝ ∞ (b j) ∧
      (∀ x, |a j x| ≤ M) ∧ (∀ x, |b j x| ≤ D) ∧ EqOn (partialDeriv i (a j)) (b j) K) ∧
      ∀ᵐ x ∂volume.restrict Ω, Tendsto (fun j => a j x) atTop (𝓝 (u x)) ∧
        Tendsto (fun j => b j x) atTop (𝓝 (v x)) := by
  obtain ⟨δ, hδ, hsub⟩ := hk.exists_cthickening_subset_open hΩ hs
  obtain ⟨r, _, hr, hlim⟩ := exists_seq_strictAnti_tendsto' hδ
  let p (j : ℕ) : ContDiffBump (0 : E n) :=
    ⟨r j / 2, r j, half_pos (hr j).1, half_lt_self (hr j).1⟩
  have hratio (j : ℕ) : (p j).rOut ≤ 2 * (p j).rIn := (mul_div_cancel₀ _ two_ne_zero).ge
  have hm {f : E n → ℝ} (hf : IntegrableOn f Ω) (j : ℕ) : ContDiff ℝ ∞ (moll Ω (p j) f) :=
    (p j).hasCompactSupport_normed.contDiff_convolution_right (lsmul ℝ ℝ)
      (hf.integrable_indicator hΩ.measurableSet).locallyIntegrable (p j).contDiff_normed
  refine ⟨fun j => moll Ω (p j) u, fun j => moll Ω (p j) v, fun j => ⟨hm hu j, hm hv j,
    moll_bound hΩ _ hM h₁, moll_bound hΩ _ hD h₂, ?_⟩,
    (moll_tendsto hΩ hu (b := p) hlim hratio).and (moll_tendsto hΩ hv hlim hratio)⟩
  intro x hx
  exact moll_partial hΩ hu hw _ ((closedBall_subset_closedBall (hr j).2.le).trans
    ((closedBall_subset_cthickening hx δ).trans hsub))

end

end MathlibExt.Analysis.PDE.EllipticRegularityWanted
