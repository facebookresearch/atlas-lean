/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.FinslerProjectiveRigidityHyperbolicSurfaceAIMGeometryProblem268

/-!
# Tests for projectively equivalent Finsler metrics on closed hyperbolic surfaces

* `exists_counterexample` unfolds `projectiveRigidity_refuted`: some closed surface carrying a
  hyperbolic metric has Finsler metrics `F₁` and `F₂`, every geodesic of `F₁` being up to
  parametrization a geodesic of `F₂`, such that `F₁ = c F₂ + β` for no `c > 0` and no closed 1-form
  `β`. `exists_not_proportional` specializes to the zero 1-form (`isClosedOneForm_zero`).
* `isClosedOneForm_mfderiv`, `isClosedOneForm_dx` and `not_isClosedOneForm_euclidean`: the
  differential of a smooth function is a closed 1-form, the form `dx` on the plane is closed and
  takes the values `1` and `-1`, and the Euclidean norm is not a closed 1-form, because closed
  1-forms are odd (`isClosedOneForm_neg`).
* `geodesicsAreGeodesics_refl`, `rigidity_of_proportional` and `scaled_reversible_eq`: the
  hypothesis of the question holds between a metric and itself, its conclusion holds for
  proportional metrics, and between reversible metrics the closed 1-form in the conclusion vanishes.
-/

open Bundle Manifold Set
open scoped Manifold ContDiff
open MathlibExt.Geometry.FinslerProjectiveRigidityHyperbolicSurfaceAIMGeometryProblem268Wanted

namespace MathlibExtTest.Geometry.FinslerProjectiveRigidityHyperbolicSurfaceAIMGeometryProblem268

/-! ### The refutation, unfolded -/

/-- Some closed surface carrying a hyperbolic metric has Finsler metrics `F₁` and `F₂` with every
geodesic of `F₁` a reparametrized geodesic of `F₂`, such that for every `c > 0` and every closed
1-form `β` the metrics `F₁` and `c F₂ + β` differ at some tangent vector. -/
theorem exists_counterexample :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace E2 M) (_ : IsManifold (𝓡 2) ∞ M),
      T2Space M ∧ CompactSpace M ∧ ConnectedSpace M ∧ CarriesHyperbolicMetric M ∧
      ∃ F₁ F₂ : FinslerMetric (𝓡 2) M, GeodesicsAreGeodesics F₁ F₂ ∧
        ∀ c : ℝ, 0 < c → ∀ β : TangentBundle (𝓡 2) M → ℝ, IsClosedOneForm β →
          ∃ v : TangentBundle (𝓡 2) M, F₁ v ≠ c * F₂ v + β v := by
  by_contra hcon
  refine projectiveRigidity_refuted ?_
  intro M _ _ _ _ _ _ hM F₁ F₂ hF
  by_contra hno
  refine hcon ⟨M, _, _, _, inferInstance, inferInstance, inferInstance, hM, F₁, F₂, hF, ?_⟩
  intro c hc β hβ
  by_contra hv
  exact hno ⟨c, hc, β, hβ, fun v ↦ not_not.mp fun h ↦ hv ⟨v, h⟩⟩

/-! ### Closed 1-forms -/

/-- The differential of a smooth function is a closed 1-form. -/
theorem isClosedOneForm_mfderiv {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] {f : M → ℝ}
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f) :
    IsClosedOneForm fun v : TangentBundle (𝓡 2) M ↦ mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f v.1 v.2 :=
  fun _ ↦ ⟨univ, isOpen_univ, trivial, f, hf.contMDiffOn, fun _ _ _ ↦ rfl⟩

/-- The zero form is closed. -/
theorem isClosedOneForm_zero {M : Type} [TopologicalSpace M] [ChartedSpace E2 M] :
    IsClosedOneForm fun _ : TangentBundle (𝓡 2) M ↦ (0 : ℝ) := by
  refine fun _ ↦ ⟨univ, isOpen_univ, trivial, fun _ ↦ 0, contMDiffOn_const, fun y _ w ↦ ?_⟩
  rw [mfderiv_const]
  rfl

/-- A closed 1-form is odd on each tangent space. -/
theorem isClosedOneForm_neg {M : Type} [TopologicalSpace M] [ChartedSpace E2 M]
    {β : TangentBundle (𝓡 2) M → ℝ} (hβ : IsClosedOneForm β) (y : M) (w : TangentSpace (𝓡 2) y) :
    β ⟨y, -w⟩ = -β ⟨y, w⟩ := by
  obtain ⟨U, -, hy, f, -, hf⟩ := hβ y
  rw [hf y hy, hf y hy]
  exact map_neg (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f y) w

/-- The first coordinate of the plane, as a continuous linear form. -/
noncomputable def fstForm : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)

/-- The form `dx` on the plane is closed, with value `1` on the first basis vector and `-1` on its
opposite, at every point. -/
theorem isClosedOneForm_dx : IsClosedOneForm (fun v : TangentBundle (𝓡 2) E2 ↦ fstForm v.2) ∧
    fstForm (EuclideanSpace.single 0 1) = 1 ∧ fstForm (-EuclideanSpace.single 0 1) = -1 := by
  refine ⟨?_, by simp [fstForm], by simp [fstForm]⟩
  refine fun _ ↦ ⟨univ, isOpen_univ, trivial, fstForm, fstForm.contMDiff.contMDiffOn, ?_⟩
  intro y _ w
  rw [mfderiv_eq_fderiv, fstForm.fderiv]
  rfl

/-- The Euclidean norm on the plane is not a closed 1-form: it is even and nonzero. -/
theorem not_isClosedOneForm_euclidean :
    ¬ IsClosedOneForm (FinslerMetric.euclidean : FinslerMetric (𝓡 2) E2).toFun := by
  intro h
  let u : E2 := EuclideanSpace.single 0 1
  have h1 := isClosedOneForm_neg h 0 u
  have h2 := FinslerMetric.euclidean_isReversible (F := E2) ⟨0, u⟩
  have h3 : (FinslerMetric.euclidean : FinslerMetric (𝓡 2) E2).toFun ⟨0, u⟩ = 1 := by
    change ‖u‖ = 1
    simp [u]
  change FinslerMetric.euclidean.toFun ⟨0, -u⟩ = FinslerMetric.euclidean.toFun ⟨0, u⟩ at h2
  have h4 : (1 : ℝ) = -1 := h3.symm.trans (h2.symm.trans (h1.trans (congrArg Neg.neg h3)))
  norm_num at h4

/-! ### Hypothesis and conclusion -/

/-- Every Finsler metric has the same geodesics as itself. -/
theorem geodesicsAreGeodesics_refl {M : Type} [TopologicalSpace M] [ChartedSpace E2 M]
    [IsManifold (𝓡 2) ∞ M] (F : FinslerMetric (𝓡 2) M) : GeodesicsAreGeodesics F F :=
  fun _ hγ ↦ ⟨OrderIso.refl ℝ, hγ⟩

/-- The conclusion of the question holds for proportional metrics, with the zero form. -/
theorem rigidity_of_proportional {M : Type} [TopologicalSpace M] [ChartedSpace E2 M]
    [IsManifold (𝓡 2) ∞ M] {F₁ F₂ : FinslerMetric (𝓡 2) M} {c : ℝ} (hc : 0 < c)
    (h : ∀ v, F₁ v = c * F₂ v) :
    ∃ c : ℝ, 0 < c ∧ ∃ β : TangentBundle (𝓡 2) M → ℝ, IsClosedOneForm β ∧
      ∀ v : TangentBundle (𝓡 2) M, F₁ v = c * F₂ v + β v :=
  ⟨c, hc, _, isClosedOneForm_zero, fun v ↦ by rw [h v, add_zero]⟩

/-- Between reversible metrics the closed 1-form of the conclusion vanishes. -/
theorem scaled_reversible_eq {M : Type} [TopologicalSpace M] [ChartedSpace E2 M]
    [IsManifold (𝓡 2) ∞ M] {F₁ F₂ : FinslerMetric (𝓡 2) M} (h₁ : F₁.IsReversible)
    (h₂ : F₂.IsReversible) {c : ℝ} {β : TangentBundle (𝓡 2) M → ℝ} (hβ : IsClosedOneForm β)
    (h : ∀ v : TangentBundle (𝓡 2) M, F₁ v = c * F₂ v + β v) (v : TangentBundle (𝓡 2) M) :
    F₁ v = c * F₂ v := by
  have h3 := h ⟨v.1, -v.2⟩
  rw [h₁ v, h₂ v, isClosedOneForm_neg hβ v.1 v.2] at h3
  have h4 := h v
  change F₁ v = c * F₂ v + -β v at h3
  linarith

/-- The two metrics of the counterexample are not proportional, although every geodesic of the
first is a reparametrized geodesic of the second. -/
theorem exists_not_proportional :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace E2 M) (_ : IsManifold (𝓡 2) ∞ M),
      CompactSpace M ∧ CarriesHyperbolicMetric M ∧ ∃ F₁ F₂ : FinslerMetric (𝓡 2) M,
        GeodesicsAreGeodesics F₁ F₂ ∧ ∀ c : ℝ, 0 < c → ∃ v, F₁ v ≠ c * F₂ v := by
  obtain ⟨M, _, _, _, -, hc, -, hM, F₁, F₂, hF, hne⟩ := exists_counterexample
  refine ⟨M, _, _, _, hc, hM, F₁, F₂, hF, fun c hc ↦ ?_⟩
  obtain ⟨v, hv⟩ := hne c hc _ isClosedOneForm_zero
  exact ⟨v, by simpa using hv⟩

end MathlibExtTest.Geometry.FinslerProjectiveRigidityHyperbolicSurfaceAIMGeometryProblem268
