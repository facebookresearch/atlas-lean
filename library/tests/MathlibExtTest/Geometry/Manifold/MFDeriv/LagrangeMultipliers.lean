/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import MathlibExt.Geometry.Manifold.MFDeriv.LagrangeMultipliers

@[expose] public section

open scoped Manifold ContDiff Topology

namespace MathlibExtTest.Geometry.Manifold.MFDeriv.LagrangeMultipliers

/-! Fermat's theorem on a manifold without boundary: `x ↦ x ^ 2` on `ℝ` has a minimum at `0`. -/

example : mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ ↦ x ^ 2) 0 = 0 :=
  IsLocalMin.mfderiv_eq_zero (Filter.Eventually.of_forall fun x ↦ by simpa using sq_nonneg x)
    (BoundarylessManifold.isInteriorPoint)

/-! Fermat's theorem fails at boundary points: on the closed half-line `EuclideanHalfSpace 1`,
the coordinate function has a minimum at the boundary point `0` but a nonzero derivative. -/

/-- The coordinate function of the closed half-line. -/
private def coord (p : EuclideanHalfSpace 1) : ℝ := p.1 0

example : IsLocalMin coord 0 ∧ ¬ (𝓡∂ 1).IsInteriorPoint (0 : EuclideanHalfSpace 1) ∧
    mfderiv (𝓡∂ 1) 𝓘(ℝ) coord 0 ≠ 0 := by
  set L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hL : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ) coord 0 L := by
    refine ⟨(PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val |>.continuousAt, ?_⟩
    have h : HasFDerivWithinAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) L
        (Set.range (𝓡∂ 1)) 0 := (PiLp.hasFDerivAt_apply 2 0 0).hasFDerivWithinAt
    refine h.congr (fun y hy ↦ ?_)
      (by simp [writtenInExtChartAt, coord, modelWithCornersEuclideanHalfSpace_symm_apply])
    rw [range_modelWithCornersEuclideanHalfSpace] at hy
    simp [writtenInExtChartAt, coord, modelWithCornersEuclideanHalfSpace_symm_apply_of_le hy]
  refine ⟨Filter.Eventually.of_forall fun p ↦ p.2, ?_, ?_⟩
  · simp only [ModelWithCorners.IsInteriorPoint, interior_range_modelWithCornersEuclideanHalfSpace]
    simp only [Set.mem_ofPred_eq, not_lt]
    exact le_of_eq rfl
  · rw [hL.mfderiv]
    intro h
    have := congrArg (fun φ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ ↦ φ (EuclideanSpace.single 0 1)) h
    change (1 : ℝ) = 0 at this
    exact one_ne_zero this

/-! Lagrange multipliers: on the unit circle `x² + y² = 1` in `ℝ²`, the function `x` is
maximal at `(1, 0)`, so its derivative is a multiple of the derivative of `x² + y²`. -/

/-- The constraint `x² + y²`. -/
private def normSq (v : ℝ × ℝ) : ℝ := v.1 ^ 2 + v.2 ^ 2

example : ∃ c : ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) Prod.fst (1, 0) : ℝ × ℝ →L[ℝ] ℝ) =
    c • (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) normSq (1, 0) : ℝ × ℝ →L[ℝ] ℝ) := by
  have hφ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) 1 normSq (1, 0) := by
    unfold normSq
    exact (by fun_prop : ContDiff ℝ 1 fun v : ℝ × ℝ ↦ v.1 ^ 2 + v.2 ^ 2).contMDiff.contMDiffAt
  have hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) 1 (Prod.fst : ℝ × ℝ → ℝ) (1, 0) :=
    (contDiff_fst (𝕜 := ℝ) (n := 1)).contMDiff.contMDiffAt
  have hmax : IsLocalExtrOn (Prod.fst : ℝ × ℝ → ℝ) {v | normSq v = normSq (1, 0)} (1, 0) := by
    refine Or.inr (Filter.eventually_of_mem self_mem_nhdsWithin fun v hv ↦ ?_)
    simp only [Set.mem_ofPred_eq, normSq] at hv
    nlinarith [sq_nonneg v.2, sq_nonneg (v.1 - 1)]
  refine hmax.exists_eq_smul_mfderiv BoundarylessManifold.isInteriorPoint hf hφ ?_
  intro h
  have hd := ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((1 : ℝ), (0 : ℝ)))).pow 2).add
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := ((1 : ℝ), (0 : ℝ)))).pow 2)
  have hn : normSq = (fun x : ℝ × ℝ ↦ x.1 ^ 2) + fun x ↦ x.2 ^ 2 := rfl
  rw [hn, (hasMFDerivAt_iff_hasFDerivAt.mpr hd).mfderiv] at h
  have := congrArg (fun φ : ℝ × ℝ →L[ℝ] ℝ ↦ φ (1, 0)) h
  norm_num at this
  change (2 : ℝ) = 0 at this
  norm_num at this

/-! Fermat's theorem at an interior point of a manifold with boundary: on the closed half-line,
`p ↦ (p - 1) ^ 2` has a minimum at the interior point `1`. -/

/-- The point `1` of the closed half-line. -/
private noncomputable def one : EuclideanHalfSpace 1 := ⟨EuclideanSpace.single 0 1, by simp⟩

example : mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun p : EuclideanHalfSpace 1 ↦ (p.1 0 - 1) ^ 2) one = 0 := by
  refine IsLocalMin.mfderiv_eq_zero (Filter.Eventually.of_forall fun p ↦ ?_) ?_
  · simp [one]
    positivity
  · simp only [ModelWithCorners.IsInteriorPoint, interior_range_modelWithCornersEuclideanHalfSpace]
    simp [one]

/-! Lagrange multipliers with two independent constraints: on the circle `x² + y² = 1, z = 0` in
`ℝ³`, the function `x` is maximal at `(1, 0, 0)`, so its derivative is a combination of the
derivatives of `x² + y²` and `z`. -/

/-- The constraint `x² + y²`. -/
private def cyl (v : ℝ × ℝ × ℝ) : ℝ := v.1 ^ 2 + v.2.1 ^ 2

/-- The constraint `z`. -/
private def height (v : ℝ × ℝ × ℝ) : ℝ := v.2.2

example : ∃ Λ : Fin 2 → ℝ,
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) Prod.fst ((1 : ℝ), (0 : ℝ), (0 : ℝ)) : ℝ × ℝ × ℝ →L[ℝ] ℝ) =
      ∑ i, Λ i • (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) (![cyl, height] i) (1, 0, 0) :
        ℝ × ℝ × ℝ →L[ℝ] ℝ) := by
  set x₀ : ℝ × ℝ × ℝ := (1, 0, 0)
  have hcyl : HasFDerivAt cyl _ x₀ := ((hasFDerivAt_fst (𝕜 := ℝ) (p := x₀)).pow 2).add
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := x₀)).fst.pow 2)
  have hheight : HasFDerivAt height _ x₀ := (hasFDerivAt_snd (𝕜 := ℝ) (p := x₀)).snd
  have hφ : ∀ i, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) 1 (![cyl, height] i) x₀ := by
    intro i
    fin_cases i
    · exact (by unfold cyl; fun_prop : ContDiff ℝ 1 cyl).contMDiff.contMDiffAt
    · exact (by unfold height; fun_prop : ContDiff ℝ 1 height).contMDiff.contMDiffAt
  have hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) 1 (Prod.fst : ℝ × ℝ × ℝ → ℝ) x₀ :=
    (contDiff_fst (𝕜 := ℝ) (n := 1)).contMDiff.contMDiffAt
  have hmax : IsLocalExtrOn (Prod.fst : ℝ × ℝ × ℝ → ℝ)
      {v | ∀ i, ![cyl, height] i v = ![cyl, height] i x₀} x₀ := by
    refine Or.inr (Filter.eventually_of_mem self_mem_nhdsWithin fun v hv ↦ ?_)
    have h0 := hv 0
    simp only [Matrix.cons_val_zero, cyl, x₀] at h0
    nlinarith [sq_nonneg v.2.1, sq_nonneg (v.1 - 1)]
  refine hmax.exists_eq_sum_smul_mfderiv_of_linearIndependent BoundarylessManifold.isInteriorPoint
    hf hφ ?_
  have e0 := (hasMFDerivAt_iff_hasFDerivAt.mpr hcyl).mfderiv
  have e1 := (hasMFDerivAt_iff_hasFDerivAt.mpr hheight).mfderiv
  refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
  have h1 := DFunLike.congr_fun hg ((1 : ℝ), (0 : ℝ), (0 : ℝ))
  have h2 := DFunLike.congr_fun hg ((0 : ℝ), (0 : ℝ), (1 : ℝ))
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    add_apply, smul_apply, e0, e1] at h1 h2
  norm_num [x₀] at h1 h2
  intro i
  fin_cases i
  · simpa using h1
  · simpa [h1] using h2

end MathlibExtTest.Geometry.Manifold.MFDeriv.LagrangeMultipliers
