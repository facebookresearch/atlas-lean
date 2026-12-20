/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Adjunction.MapCochainComplex
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# K-injectivity under a right adjoint with exact left adjoint

The exact left adjoint sends acyclic complexes to acyclic complexes. Adjunction
then transfers the homotopy-zero property of a K-injective complex to its image
under the right adjoint. All complexes are indexed by the integers.
-/

@[expose] public noncomputable section

namespace CategoryTheory

open Limits

universe uC uD vC vD

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
  [Abelian C] [Abelian D] {L : D ⥤ C} {G : C ⥤ D}
  [L.Additive] [G.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]

/-- K-injectivity transfers through a right adjoint whose left adjoint is exact. -/
theorem Adjunction.isKInjective_map_rightAdjoint (h : L ⊣ G)
    (I : CochainComplex C ℤ) [I.IsKInjective] :
    ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).IsKInjective := by
  refine { nonempty_homotopy_zero := ?_ }
  intro A f hA
  let a := h.mapCochainComplex
  let g : (L.mapHomologicalComplex (ComplexShape.up ℤ)).obj A ⟶ I :=
    (a.homEquiv A I).symm f
  have hLA : ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj A).Acyclic := by
    intro i
    change ((A.sc i).map L).Exact
    exact (hA i).map L
  let hh := (G.mapHomotopy (CochainComplex.IsKInjective.homotopyZero g hLA)).compLeft
    (a.unit.app A)
  have hη : a.unit.app A ≫
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).map g = f := by
    simpa only [Adjunction.homEquiv_unit] using (a.homEquiv A I).apply_symm_apply f
  have hz : a.unit.app A ≫
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (0 : (L.mapHomologicalComplex (ComplexShape.up ℤ)).obj A ⟶ I) = 0 := by
    simp only [Functor.map_zero, Limits.comp_zero]
  exact ⟨(Homotopy.ofEq hη.symm).trans (hh.trans (Homotopy.ofEq hz))⟩

end CategoryTheory
