/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.CauchyGreen
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Cutoff functions on the plane

Smooth cutoffs in a real-linear coordinate and near a compact set, with bounded `∂/∂z̄`.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal

open Set Filter Complex
open scoped Topology Manifold ContDiff
open MathlibExt.Analysis.Complex.HartogsWanted

/-- A bound for the real derivative on unit vectors is a bound for `∂/∂z̄`. -/
private theorem norm_barDeriv_le {f : ℂ → ℂ} {z : ℂ} {D : ℝ}
    (hD : ∀ v : ℂ, ‖v‖ = 1 → ‖fderiv ℝ f z v‖ ≤ D) : ‖barDeriv f z‖ ≤ D := by
  have h2 : ‖fderiv ℝ f z 1 + I * fderiv ℝ f z I‖ ≤ D + D := by
    refine (norm_add_le _ _).trans (add_le_add (hD 1 norm_one) ?_)
    rw [norm_mul, Complex.norm_I, one_mul]
    exact hD I Complex.norm_I
  have h3 : ‖(2 : ℂ)‖ = 2 := by norm_num
  unfold barDeriv
  rw [norm_mul, norm_inv, h3]
  linarith

/-- The derivative of the smooth transition is bounded. -/
private theorem exists_deriv_smoothTransition_le : ∃ D : ℝ, 0 ≤ D ∧
    ∀ x, ‖deriv Real.smoothTransition x‖ ≤ D := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by norm_num)
  have hs : HasCompactSupport (deriv Real.smoothTransition) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun x hx => ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds hx] with y hy
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
      rw [hev.deriv_eq, deriv_const]
    · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
      rw [hev.deriv_eq, deriv_const]
  obtain ⟨D, hD⟩ := hs.exists_bound_of_continuous hc
  exact ⟨max 0 D, le_max_left _ _, fun x => (hD x).trans (le_max_right _ _)⟩

/-- A smooth function equal to `0` where `ℓ ≤ c` and to `1` where `ℓ ≥ d`, with bounded `∂/∂z̄`. -/
theorem exists_linear_cutoff (ℓ : ℂ →L[ℝ] ℝ) {c d : ℝ} (hcd : c < d) :
    ∃ (χ : ℂ → ℂ) (M : ℝ), (∀ n : ℕ∞, ContDiff ℝ n χ) ∧ (∀ z, ℓ z ≤ c → χ z = 0) ∧
      (∀ z, d ≤ ℓ z → χ z = 1) ∧ (∀ z, ‖χ z‖ ≤ 1) ∧ ∀ z, ‖barDeriv χ z‖ ≤ M := by
  obtain ⟨D, hD0, hD⟩ := exists_deriv_smoothTransition_le
  have hdc : 0 < d - c := sub_pos.2 hcd
  let s : ℂ → ℝ := fun z => (ℓ z - c) / (d - c)
  have hs : ∀ n : ℕ∞, ContDiff ℝ n s := fun n => (ℓ.contDiff.sub contDiff_const).div_const _
  let χ : ℂ → ℂ := fun z => (Real.smoothTransition (s z) : ℂ)
  have hsd : ∀ z, HasFDerivAt s ((d - c)⁻¹ • ℓ) z := fun z => by
    have h := ((ℓ.hasFDerivAt (x := z)).sub_const c).mul_const (d - c)⁻¹
    simpa only [s, div_eq_mul_inv] using h
  have hχd : ∀ z, HasFDerivAt χ (Complex.ofRealCLM.comp
      (deriv Real.smoothTransition (s z) • ((d - c)⁻¹ • ℓ))) z := fun z => by
    have h1 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (s z)) (s z) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _).hasDerivAt
    exact Complex.ofRealCLM.hasFDerivAt.comp z (h1.comp_hasFDerivAt z (hsd z))
  refine ⟨χ, D * ((d - c)⁻¹ * ‖ℓ‖), fun n => ?_, fun z hz => ?_, fun z hz => ?_, fun z => ?_,
    fun z => ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp ((Real.smoothTransition.contDiff (n := n)).comp (hs n))
  · have h : s z ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hdc.le
    simp only [χ, Real.smoothTransition.zero_of_nonpos h, Complex.ofReal_zero]
  · have h : 1 ≤ s z := (one_le_div hdc).2 (by linarith)
    simp only [χ, Real.smoothTransition.one_of_one_le h, Complex.ofReal_one]
  · simp only [χ]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · refine norm_barDeriv_le fun v hv => ?_
    rw [(hχd z).fderiv]
    change ‖((deriv Real.smoothTransition (s z) * ((d - c)⁻¹ * ℓ v) : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, norm_mul, norm_mul, norm_inv, Real.norm_of_nonneg hdc.le]
    refine mul_le_mul (hD _) (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hdc.le)) (by positivity)
      hD0
    simpa only [hv, mul_one] using ℓ.le_opNorm v

/-- A `C²` function equal to `1` on a closed set and supported in a compact neighbourhood of it. -/
theorem exists_compact_cutoff {K s : Set ℂ} (hK : IsCompact K) (hs : IsClosed s)
    (hsK : s ⊆ interior K) : ∃ (κ : ℂ → ℂ) (M : ℝ), ContDiff ℝ 2 κ ∧ tsupport κ ⊆ K ∧
      (∀ z, ‖κ z‖ ≤ 1) ∧ (∀ z ∈ s, κ z = 1) ∧ ∀ z, ‖barDeriv κ z‖ ≤ M := by
  obtain ⟨f, hf1, hf0, hfI⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (n := 2) 𝓘(ℝ, ℂ) hs hsK
  let κ : ℂ → ℂ := fun z => (f z : ℂ)
  have hκ : ContDiff ℝ 2 κ := Complex.ofRealCLM.contDiff.comp f.contMDiff.contDiff
  have hκK : tsupport κ ⊆ K := by
    refine closure_minimal (fun z hz => ?_) hK.isClosed
    by_contra h
    exact hz (by simp [κ, hf0 z h])
  have hκc : HasCompactSupport κ := hK.of_isClosed_subset (isClosed_tsupport κ) hκK
  obtain ⟨D, hD⟩ := (hκc.fderiv ℝ).exists_bound_of_continuous
    (hκ.continuous_fderiv (by norm_num))
  refine ⟨κ, D, hκ, hκK, fun z => ?_, fun z hz => ?_, fun z => ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hfI z).1]
    exact (hfI z).2
  · have h : f z = 1 := hf1.self_of_nhdsSet z hz
    change ((f z : ℝ) : ℂ) = 1
    rw [h, Complex.ofReal_one]
  · refine norm_barDeriv_le fun v hv => ?_
    simpa only [hv, mul_one] using ((fderiv ℝ κ z).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hD z) (norm_nonneg v))

end MathlibExt.AlgebraicGeometry.RegularSingularEssentiallySurjective.Internal
