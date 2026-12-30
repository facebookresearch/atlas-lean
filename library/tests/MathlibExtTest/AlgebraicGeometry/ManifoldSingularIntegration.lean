/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ManifoldSingularIntegration
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Normalization, the value at a vertex, and the cochain square of the constructed map. -/

open CategoryTheory MeasureTheory
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.ManifoldDifferentialForms
open MathlibExt.AlgebraicGeometry.SmoothManifoldSingularModels
open MathlibExt.AlgebraicGeometry.RealDeRhamSingularModels
open scoped Manifold ContDiff Simplicial

variable {n p : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] [ExteriorTheory ℝ (Coordinates n) M]

local notation "J" => native_smooth_singular_integration (n := n) (M := M)

noncomputable example : SingularIntegrationSource (n := n) (M := M) := J

attribute [local instance] native_smooth_singular_source

local notation "S" => smoothSingularSet (n := n) (M := M)

example (α : GlobalForms ℝ (Coordinates n) M p) (σ : S _⦋p⦌) :
    smoothCochainValue (n := n) ℝ p (((J).map.f p).hom α) σ =
      integrateSmoothSimplex (n := n) p α σ :=
  (J).normalized p α σ

example (α : GlobalForms ℝ (Coordinates n) M 0) (σ : S _⦋0⦌) :
    smoothCochainValue (n := n) ℝ 0 (((J).map.f 0).hom α) σ =
      α.val ⟨(Classical.choice σ.property).map 0, trivial⟩ (fun _ => 0) := by
  rw [(J).normalized]
  have h : standardParameterDomain 0 = Set.univ := by
    ext
    simp [standardParameterDomain]
  unfold integrateSmoothSimplex
  rw [h, volume_euclideanSpace_eq_dirac (Fin 0), setIntegral_univ, integral_dirac]
  congr 1
  exact Subsingleton.elim _ _

example :
    (J).map.f p ≫ (smoothSingularCochains (n := n) (M := M) ℝ).d p (p + 1) =
      (realDeRhamComplex (n := n) (M := M)).d p (p + 1) ≫ (J).map.f (p + 1) :=
  (J).map.comm p (p + 1)
