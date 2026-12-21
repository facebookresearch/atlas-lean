/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.RegularLevelSet

@[expose] public section

namespace MathlibExtTest.Geometry.Manifold.RegularLevelSet

open scoped _root_.Manifold ContDiff

/-- The first coordinate `ℂ² → ℂ`, a linear surjection. -/
noncomputable def lineCoord : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0

theorem surjective_fderiv_lineCoord (x : Fin 2 → ℂ) :
    Function.Surjective (fderiv ℂ lineCoord x) := by
  rw [lineCoord.fderiv]
  intro c
  exact ⟨Pi.single 0 c, by simp [lineCoord]⟩

/-- The charted-space structure on the line `{z₀ = 0}` in `ℂ²`. -/
@[instance_reducible]
noncomputable def lineChartedSpace : ChartedSpace ℂ (lineCoord ⁻¹' {(0 : ℂ)}) :=
  RegularLevelSet.chartedSpace (n := ω) (U := Set.univ) isOpen_univ (Set.subset_univ _)
    lineCoord.contDiff.contDiffOn (by simp) (fun x _ => surjective_fderiv_lineCoord x) (by simp)

-- The line `{z₀ = 0}` in `ℂ²` is an analytic complex manifold modelled on `ℂ`, and its inclusion
-- into `ℂ²` is analytic.
example : letI := lineChartedSpace; IsManifold 𝓘(ℂ, ℂ) ω (lineCoord ⁻¹' {(0 : ℂ)}) :=
  RegularLevelSet.isManifold (n := ω) (U := Set.univ) isOpen_univ (Set.subset_univ _)
    lineCoord.contDiff.contDiffOn (by simp) (fun x _ => surjective_fderiv_lineCoord x) (by simp)

example : letI := lineChartedSpace
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 2 → ℂ) ω (Subtype.val : lineCoord ⁻¹' {(0 : ℂ)} → Fin 2 → ℂ) :=
  RegularLevelSet.contMDiff_val (n := ω) (U := Set.univ) isOpen_univ (Set.subset_univ _)
    lineCoord.contDiff.contDiffOn (by simp) (fun x _ => surjective_fderiv_lineCoord x) (by simp)

-- The chart at a point of the line sends it to `0`.
example (a : lineCoord ⁻¹' {(0 : ℂ)}) : (letI := lineChartedSpace; chartAt ℂ a a) = 0 :=
  RegularLevelSet.chartAt_self_eq_zero (n := ω) (U := Set.univ) isOpen_univ (Set.subset_univ _)
    lineCoord.contDiff.contDiffOn (by simp) (fun x _ => surjective_fderiv_lineCoord x) (by simp) a

-- The general statements: real regular level sets, and fibres of holomorphic maps `ℂⁿ → ℂᵐ`.
example {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup H]
    [NormedSpace ℝ H] [FiniteDimensional ℝ H] {f : E → F} {y : F}
    (hf : ContDiff ℝ ∞ f) (hsurj : ∀ x ∈ f ⁻¹' {y}, Function.Surjective (fderiv ℝ f x))
    (hdim : Module.finrank ℝ H + Module.finrank ℝ F = Module.finrank ℝ E) :
    letI := RegularLevelSet.chartedSpace (U := Set.univ) isOpen_univ (Set.subset_univ _)
      hf.contDiffOn
      (by simp) hsurj hdim
    IsManifold 𝓘(ℝ, H) ∞ (f ⁻¹' {y}) :=
  RegularLevelSet.isManifold _ _ _ _ _ _

example {n m : ℕ} (hmn : m ≤ n) {f : (Fin n → ℂ) → (Fin m → ℂ)} {y : Fin m → ℂ}
    (hf : Differentiable ℂ f) (hsurj : ∀ x ∈ f ⁻¹' {y}, Function.Surjective (fderiv ℂ f x)) :
    letI := RegularLevelSet.chartedSpace (H := Fin (n - m) → ℂ) (U := Set.univ) isOpen_univ
      (Set.subset_univ _)
      (Complex.contDiffOn_infty_of_differentiableOn_pi isOpen_univ hf.differentiableOn) (by simp)
      hsurj (by simp only [Module.finrank_fin_fun]; omega)
    IsManifold 𝓘(ℂ, Fin (n - m) → ℂ) ∞ (f ⁻¹' {y}) :=
  RegularLevelSet.isManifold_of_differentiableOn hmn isOpen_univ (Set.subset_univ _)
    hf.differentiableOn hsurj

end MathlibExtTest.Geometry.Manifold.RegularLevelSet
