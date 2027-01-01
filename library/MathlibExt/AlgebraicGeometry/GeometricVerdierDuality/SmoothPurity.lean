/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import MathlibExt.AlgebraicGeometry.ComplexPointsSmoothCharts
public import MathlibExt.AlgebraicGeometry.GeometricVerdierDuality.Atlas

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# The dualizing complex of a smooth complex variety

The dualizing complex of the complex points of a complex variety which is smooth of relative
dimension `d` over `ℂ` is the constant sheaf `ℚ` shifted by `2 d`.

Sources: Kashiwara--Schapira, *Sheaves on Manifolds*, §§3.1--3.3; Dimca,
*Sheaves in Topology*, Chapter 3.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.BettiRealization
open MathlibExt.AlgebraicGeometry.CompactSupportBetti

namespace MathlibExt.AlgebraicGeometry.GeometricVerdierDuality

/-- The charts of the complex points of a complex scheme with values in `ℝ^{2d}` obtained from the
holomorphic charts with values in `ℂ^d` by the isomorphism `realCoord d`. -/
def holomorphicAtlas (X : ComplexScheme) (d : ℕ) :
    Set (OpenPartialHomeomorph (space X) (Fin (2 * d) → ℝ)) :=
  {e | ∃ φ : OpenPartialHomeomorph (ComplexPoints X.hom) (Fin d → ℂ),
    IsHolomorphicChart φ ∧ e = φ.transHomeomorph (realCoord d).toHomeomorph}

/-- The transition map between two charts of `holomorphicAtlas X d` coincides, near the image of
every common point, with a homeomorphism of `ℝ^{2d}` of degree one. -/
theorem holomorphicAtlas_transition {X : ComplexScheme} {d : ℕ}
    {e e' : OpenPartialHomeomorph (space X) (Fin (2 * d) → ℝ)} (he : e ∈ holomorphicAtlas X d)
    (he' : e' ∈ holomorphicAtlas X d) {x : space X} (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    ∃ G : (Fin (2 * d) → ℝ) ≃ₜ (Fin (2 * d) → ℝ),
      degree G = 1 ∧ ∀ᶠ v in 𝓝 (e x), e' (e.symm v) = G v := by
  obtain ⟨φ, hφ, rfl⟩ := he
  obtain ⟨φ', hφ', rfl⟩ := he'
  obtain ⟨A, hA⟩ := hφ.exists_transition_deriv hφ' (p := x) hx hx'
  refine exists_degree_one_germ_of_complex (A := A) ?_
  have h₁ : HasStrictFDerivAt (fun w => φ' (φ.symm w))
      ((A.restrictScalars ℝ : (Fin d → ℂ) ≃L[ℝ] (Fin d → ℂ)) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      ((realCoord d).symm (realCoord d (φ x))) := by
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact hA.restrictScalars ℝ
  have h₂ := HasStrictFDerivAt.comp (g := fun w => φ' (φ.symm w)) (realCoord d (φ x)) h₁
    (realCoord d).symm.hasStrictFDerivAt
  exact HasStrictFDerivAt.comp (g := realCoord d) (realCoord d (φ x))
    (realCoord d).hasStrictFDerivAt h₂

end MathlibExt.AlgebraicGeometry.GeometricVerdierDuality

namespace WantedExt.AlgebraicGeometry.GeometricVerdierDualityWanted

open MathlibExt.AlgebraicGeometry.GeometricVerdierDuality

attribute [local instance] HasDerivedCategory.standard

/-- Smooth pure-dimensional complex varieties have the indicated dualizing
complex; the real degree is twice the algebraic relative dimension. -/
public theorem smooth_purity (X : ComplexScheme) [IsComplexVariety X]
    (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    (D : DualizingComplex (space X)) :
    Nonempty (D.obj ≅ (rationalUnit (space X))⟦(2 * d : ℤ)⟧) := by
  have : T2Space (space X) := ComplexPoints.t2Space X.hom
  have h := dualizing_iso_of_atlas D (holomorphicAtlas X d)
    (fun x => by
      obtain ⟨φ, hx, hφ⟩ := exists_holomorphicChart (d := d) (y := X.hom) x
      exact ⟨_, ⟨φ, hφ, rfl⟩, hx⟩)
    fun e he e' he' x hx hx' => holomorphicAtlas_transition he he' hx hx'
  rw [Nat.cast_mul, Nat.cast_ofNat] at h
  exact h

end WantedExt.AlgebraicGeometry.GeometricVerdierDualityWanted
