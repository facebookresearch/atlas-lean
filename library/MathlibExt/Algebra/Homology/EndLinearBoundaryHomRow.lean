/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CategoricalFourTermBoundaryLiftFibers
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The endomorphism-linear Hom boundary row

Native preadditive coyoneda retains the right endomorphism action of the test object.
For a projective test object, the boundary and second-homology obstruction form an exact
row of modules over the opposite endomorphism ring, with an epic last map. The resulting
cokernel chart identifies the entire quotient with the same homology Hom module.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe vC uC vD uD

namespace CategoryTheory.ComposableArrows.Exact

open CategoryTheory Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {S : ComposableArrows C 3} (hS : S.Exact) (H : C ⥤ D) [H.Additive]
  (P : D)

local notation "B" => hS.fourTermBoundaryTransport H
local notation "U" => cokernel (H.map (S.map' 0 1))
local notation "V" => kernel (H.map (S.map' 2 3))
local notation "H₂" => ((hS.sc' 1 2 3).map H).homology
local notation "c" => cokernel.π B ≫ (hS.secondMappedHomologyCokernelIso H).inv
local notation "L" => preadditiveCoyonedaObj P

/-- The native End(P)-opposite linear Hom maps give the boundary obstruction short complex. -/
def endBoundaryHomRow : ShortComplex (ModuleCat.{vD} (End P)ᵐᵒᵖ) :=
  ShortComplex.mk (L.map B) (L.map c) (by
    rw [← L.map_comp, ← Category.assoc, cokernel.condition, zero_comp, L.map_zero])

/-- The Hom boundary map preserves the native noncommutative right test-object action. -/
theorem endBoundaryHomRow_f_smul (r : (End P)ᵐᵒᵖ) (z : P ⟶ U) :
    (hS.endBoundaryHomRow H P).f (r • z) = r • ((hS.endBoundaryHomRow H P).f z) :=
  (L.map B).hom.map_smul r z

/-- The second-homology obstruction preserves that same native End(P)-opposite action. -/
theorem endBoundaryHomRow_g_smul (r : (End P)ᵐᵒᵖ) (y : P ⟶ V) :
    (hS.endBoundaryHomRow H P).g (r • y) = r • ((hS.endBoundaryHomRow H P).g y) :=
  (L.map c).hom.map_smul r y

variable [Projective P]

/-- Actual projectivity gives exactness of the endomorphism-linear Hom obstruction row. -/
theorem endBoundaryHomRow_exact : (hS.endBoundaryHomRow H P).Exact := by
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
  ext y
  change (∃ z : P ⟶ U, z ≫ B = y) ↔ y ≫ c = 0
  exact hS.projectiveBoundaryHomology_obstruction_iff H P y

/-- The last map is epic by a native projective factor through the actual cokernel projection. -/
instance endBoundaryHomRow_g_epi : Epi (hS.endBoundaryHomRow H P).g := by
  apply (ModuleCat.epi_iff_surjective _).2
  intro y
  refine ⟨Projective.factorThru y c, ?_⟩
  exact Projective.factorThru_comp y c

/-- The complete End(P)-opposite cokernel of Hom(boundary) is the Hom module of second homology. -/
def endBoundaryHomCokernelIso : cokernel (L.map B) ≅ L.obj H₂ :=
  (cokernelIsCokernel (L.map B)).coconePointUniqueUpToIso
    (hS.endBoundaryHomRow_exact H P).gIsCokernel

/-- The End-linear quotient chart retains the original Hom obstruction map on representatives. -/
@[reassoc]
theorem endBoundaryHomCokernelIso_π :
    cokernel.π (L.map B) ≫ (hS.endBoundaryHomCokernelIso H P).hom = L.map c :=
  (cokernelIsCokernel (L.map B)).comp_coconePointUniqueUpToIso_hom
    (hS.endBoundaryHomRow_exact H P).gIsCokernel WalkingParallelPair.one

end CategoryTheory.ComposableArrows.Exact
