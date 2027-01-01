/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.RationalDifferentials.LineBundle
import Mathlib.Tactic

/-!
# Families of differentials attached to line bundles

A line bundle whose degree on some curve is not zero in the base field gives a family of
differentials that is locally constant, but not constant, modulo regular differentials. On a smooth
projective scheme over a field of any characteristic, the degrees of line bundles on curves, reduced
to the field, satisfy the linear relations given by the finiteness of the space of such families.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace KaehlerDifferential
open MathlibExt.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.ProjectiveLineSystems (LineBundle)
open CurveAdeles

universe u

namespace MathlibExtTest.AlgebraicGeometry.RationalDifferentials.LineBundle

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [Algebra k X.functionField]
  {f : X ⟶ Spec (.of k)} [Smooth f]
  (hf : ∀ c : k, algebraMap k X.functionField c = X.germToFunctionField ⊤ (globalScalarMap f c))
include hf

private theorem exists_locallyConstant_not_constant (L : LineBundle X) {S : Scheme.{u}}
    [IsIntegral S] (γ : S ⟶ X) [IsProperCurve (γ ≫ f)]
    (h : (degree (γ ≫ f) ((Scheme.Modules.pullback γ).obj L.val) (L.2.pullback γ) : k) ≠ 0) :
    ∃ p : X → Ω[X.functionField⁄k], IsLocallyConstantModRegular hf p ∧
      ¬ ∃ w, ∀ x, p x - w ∈ regularForms (localRings hf x) := by
  obtain ⟨p, hp, hdeg⟩ := exists_isLocallyConstantModRegular_lineBundle hf
  refine ⟨p L, hp L, fun ⟨w, hw⟩ ↦ h ?_⟩
  simpa using hdeg (n := 1) (fun _ ↦ 1) (fun _ ↦ L) w (by simpa using hw) γ

private theorem exists_combination_degree_eq_zero
    (projective : ProjectiveSpace.IsProjectiveHom f) :
    ∃ r : ℕ, ∀ L : Fin (r + 1) → LineBundle X, ∃ c : Fin (r + 1) → k, c ≠ 0 ∧
      ∀ {S : Scheme.{u}} [IsIntegral S] (γ : S ⟶ X) [IsProperCurve (γ ≫ f)],
        ∑ j, c j * (degree (γ ≫ f) ((Scheme.Modules.pullback γ).obj (L j).val)
          ((L j).2.pullback γ) : k) = 0 := by
  obtain ⟨r, hr⟩ := exists_nontrivial_combination_of_isProjectiveHom hf projective
  obtain ⟨p, hp, hdeg⟩ := exists_isLocallyConstantModRegular_lineBundle hf
  refine ⟨r, fun L ↦ ?_⟩
  obtain ⟨c, hc, w, hw⟩ := hr (fun j ↦ p (L j)) fun j ↦ hp (L j)
  exact ⟨c, hc, fun γ _ ↦ hdeg c L w hw γ⟩

end MathlibExtTest.AlgebraicGeometry.RationalDifferentials.LineBundle
