/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ManifoldChernComparisonsNativeEvenDeRhamQuotientSource

/-!
# Tests for the positive even de Rham quotient

On a smooth real manifold modeled on `Coordinates n` with `ExteriorTheory`, the inverse sends
the native class of a closed two-form to its quotient class. In each degree `2 * (q + 1)`,
an exact representative has zero native homology class.
-/

open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.ManifoldDifferentialForms
open MathlibExt.AlgebraicGeometry.RealDeRhamSingularModels
open scoped Manifold ContDiff

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] [ExteriorTheory ℝ (Coordinates n) M]

example (α : closedForms ℝ (Coordinates n) M 2) :
    (native_even_deRham_quotient_source (n := n) (M := M) 0).iso.inv.hom
      (((realDeRhamComplex (n := n) (M := M)).homologyπ 2).hom
        ((closedFormCycles (n := n) (M := M) 0).hom α)) =
      (LinearMap.range (dToClosed ℝ (Coordinates n) M 1)).mkQ α := by
  let Q := native_even_deRham_quotient_source (n := n) (M := M) 0
  rw [← Q.normalized α]
  exact CategoryTheory.congr_fun Q.iso.hom_inv_id _

example (q : ℕ) (β : GlobalForms ℝ (Coordinates n) M (2 * q + 1)) :
    ((realDeRhamComplex (n := n) (M := M)).homologyπ ((2 * q + 1) + 1)).hom
      ((closedFormCycles (n := n) (M := M) q).hom (dToClosed ℝ (Coordinates n) M (2 * q + 1) β)) =
      0 := by
  let Q := native_even_deRham_quotient_source (n := n) (M := M) q
  rw [← Q.normalized]
  have exactClass : (LinearMap.range (dToClosed ℝ (Coordinates n) M (2 * q + 1))).mkQ
      (dToClosed ℝ (Coordinates n) M (2 * q + 1) β) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 ⟨β, rfl⟩
  rw [exactClass, map_zero]
