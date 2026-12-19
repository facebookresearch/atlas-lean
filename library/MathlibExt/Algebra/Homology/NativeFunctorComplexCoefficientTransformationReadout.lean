/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeFunctorComplexHomologyReadoutIso

/-!
# Actual coefficient transformations on original family homology

Native mapHomologicalComplex sends an arbitrary additive coefficient
transformation to the original family of complex maps. Assembly and
the native degree homology functor give its actual readout. Pointwise
cycle or opcycle conditions earn invertibility; no coefficient
transformation or homology comparison is required to be an Iso.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uJ vJ uD vD uE vE uI

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

variable {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {ι : Type uI} {c : ComplexShape ι}
  {H G : D ⥤ E} [H.Additive] [G.Additive]
  (a : H ⟶ G) (F : J ⥤ HomologicalComplex D c)

local notation "A" => whiskerLeft F (NatTrans.mapHomologicalComplex a c)

/-- Native original assembled coefficient maps agree with their actual family components. -/
theorem coefficientTransformation_family_map :
    ofFunctorMap A =
      (NatTrans.mapHomologicalComplex
        ((Functor.whiskeringRight J D E).map a) c).app (ofFunctor F) := by
  rfl

/-- Original natural coefficient components detect zero of the actual assembled homology map. -/
theorem coefficientTransformation_homologyMap_zero_iff (i : ι) :
    homologyMap (ofFunctorMap A) i = 0 ↔
      ∀ j : J, homologyMap ((NatTrans.mapHomologicalComplex a c).app (F.obj j)) i = 0 := by
  simpa only [] using ofFunctorMap_homologyMap_zero_iff A i

/-- Original natural components detect monicity of the actual coefficient homology readout. -/
theorem coefficientTransformation_homologyMap_mono_iff (i : ι) :
    Mono (homologyMap (ofFunctorMap A) i) ↔
      ∀ j : J, Mono (homologyMap ((NatTrans.mapHomologicalComplex a c).app (F.obj j)) i) := by
  simpa only [] using ofFunctorMap_homologyMap_mono_iff A i

/-- Original natural components detect epicity of the actual coefficient homology readout. -/
theorem coefficientTransformation_homologyMap_epi_iff (i : ι) :
    Epi (homologyMap (ofFunctorMap A) i) ↔
      ∀ j : J, Epi (homologyMap ((NatTrans.mapHomologicalComplex a c).app (F.obj j)) i) := by
  simpa only [] using ofFunctorMap_homologyMap_epi_iff A i

/-- Native original coefficient maps are quasi-isomorphisms exactly at all family components. -/
theorem coefficientTransformation_quasiIso_iff :
    QuasiIso (ofFunctorMap A) ↔
      ∀ j : J, QuasiIso ((NatTrans.mapHomologicalComplex a c).app (F.obj j)) := by
  simpa only [] using ofFunctorMap_quasiIso_iff A

/--
Original pointwise cycle isomorphisms and first-component epis earn the
actual coefficient homology transport.
-/
theorem coefficientTransformation_isIso_homologyMap_of_cycles (i : ι)
    (hK : ∀ j : J, IsIso (ShortComplex.cyclesMap (((F.obj j).sc i).mapNatTrans a)))
    (h₁ : ∀ j : J, Epi (a.app (((F.obj j).sc i).X₁))) :
    IsIso (homologyMap (ofFunctorMap A) i) := by
  rw [← ShortComplex.quasiIso_iff]
  apply (ShortComplex.quasiIso_iff_evaluation
    ((shortComplexFunctor (J ⥤ E) c i).map (ofFunctorMap A))).mpr
  intro j
  rw [ShortComplex.quasiIso_iff]
  exact ShortComplex.isIso_homologyMap_of_isIso_cyclesMap_of_epi (hK j) (h₁ j)

/--
Original pointwise opcycle isomorphisms and third-component monos earn
the actual dual coefficient homology transport.
-/
theorem coefficientTransformation_isIso_homologyMap_of_opcycles (i : ι)
    (hQ : ∀ j : J, IsIso (ShortComplex.opcyclesMap (((F.obj j).sc i).mapNatTrans a)))
    (h₃ : ∀ j : J, Mono (a.app (((F.obj j).sc i).X₃))) :
    IsIso (homologyMap (ofFunctorMap A) i) := by
  rw [← ShortComplex.quasiIso_iff]
  apply (ShortComplex.quasiIso_iff_evaluation
    ((shortComplexFunctor (J ⥤ E) c i).map (ofFunctorMap A))).mpr
  intro j
  rw [ShortComplex.quasiIso_iff]
  exact ShortComplex.isIso_homologyMap_of_isIso_opcyclesMap_of_mono (hQ j) (h₃ j)

/-- Actual original coefficient-family maps compose through the native assembly functor. -/
theorem coefficientTransformation_comp
    {K : D ⥤ E} [K.Additive] (b : G ⟶ K) :
    ofFunctorMap (whiskerLeft F (NatTrans.mapHomologicalComplex (a ≫ b) c)) =
      ofFunctorMap (whiskerLeft F (NatTrans.mapHomologicalComplex a c)) ≫
        ofFunctorMap (whiskerLeft F (NatTrans.mapHomologicalComplex b c)) := by
  apply hom_ext
  intro i
  apply NatTrans.ext
  funext j
  rfl

end HomologicalComplex
