/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DerivedDGModuliMappingKan

/-!
# Tests for Kan mapping spaces from DG frames

Check the bottom universe, horn filling by DG functors with values in a large DG category, and
the values of the derived moduli functor.
-/

open CategoryTheory SSet
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open scoped Simplicial

example (T : DGCat ℤ) (R : DGFrame ℤ T) (D : LargeDGCategory ℤ) : KanComplex (dgMapping R D) :=
  dg_cosimplicial_mapping_kan ℤ T R D

universe u

variable {k : Type u} [CommRing k] {T : DGCat k}

/- Two DG functors on the first term of a frame with the same first vertex are two faces of a DG
functor on its second term. -/
example (R : DGFrame k T) (D : LargeDGCategory k)
    (f : ∀ j : Fin 3, j ≠ 0 → (Δ[1] ⟶ dgMapping R D)) (hf : horn.IsCompatible f) :
    ∃ F : EnrichedFunctor (Cochains k) (R.diagram.obj ⦋2⦌) D,
      ∀ (j : Fin 3) (hj : j ≠ 0),
        (R.diagram.map (SimplexCategory.δ j)).comp (Cochains k) F = yonedaEquiv (f j hj) := by
  have := dg_cosimplicial_mapping_kan k T R D
  obtain ⟨φ, hφ⟩ := hf.exists_lift_of_kanComplex
  refine ⟨yonedaEquiv φ, fun j hj ↦ ?_⟩
  rw [← hφ j hj, stdSimplex.yonedaEquiv_δ_comp]
  rfl

/- The derived moduli functor takes values in Kan complexes. -/
example (R : DGFrame k (oppositeCategory T)) {N : ShuffleAlgebraFunctor k}
    {S : AffineScalarSystem N} (P : StrictPerfectSystem N S) (A : SAlg k) :
    KanComplex ((moduliFunctor R P).obj A) :=
  dg_cosimplicial_mapping_kan k _ R (P.functor.obj A)
