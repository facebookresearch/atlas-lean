/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.PointwiseShortComplexHomologyMorphisms
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Original index transformations and native pointwise homology

The native whiskeringLeft action and ShortComplex.mapNatTrans provide
the actual row map induced by a natural transformation of index functors.
Evaluation detects its original homology map. Local original cycle or
opcycle conditions earn invertibility without requiring the index
transformation itself to be invertible.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uK vK uJ vJ uD vD

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {K : Type uK} [Category.{vK} K]
  {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {L M : K ⥤ J} (a : L ⟶ M) (S : ShortComplex (J ⥤ D))

local notation "A" => (Functor.whiskeringLeft K J D).map a
local notation "aₖ" k => (evaluation J D).map (a.app k)

/-- Evaluations detect zero of the native original index-transformation homology map. -/
theorem indexTransformation_homologyMap_zero_iff :
    homologyMap (S.mapNatTrans A) = 0 ↔
      ∀ k : K, homologyMap (S.mapNatTrans (aₖ k)) = 0 := by
  simpa only [] using homologyMap_eq_zero_iff_evaluations (S.mapNatTrans A)

/-- Native pointwise criteria detect monicity of the original index-transformation map. -/
theorem indexTransformation_homologyMap_mono_iff :
    Mono (homologyMap (S.mapNatTrans A)) ↔
      ∀ k : K, Mono (homologyMap (S.mapNatTrans (aₖ k))) := by
  simpa only [] using mono_homologyMap_iff_evaluations (S.mapNatTrans A)

/-- Native pointwise criteria detect epicity of original index-transformation homology. -/
theorem indexTransformation_homologyMap_epi_iff :
    Epi (homologyMap (S.mapNatTrans A)) ↔
      ∀ k : K, Epi (homologyMap (S.mapNatTrans (aₖ k))) := by
  simpa only [] using epi_homologyMap_iff_evaluations (S.mapNatTrans A)

/-- Native evaluations detect invertibility of the original index-transformation homology map. -/
theorem indexTransformation_homologyMap_isIso_iff :
    IsIso (homologyMap (S.mapNatTrans A)) ↔
      ∀ k : K, IsIso (homologyMap (S.mapNatTrans (aₖ k))) := by
  simpa only [quasiIso_iff] using quasiIso_iff_evaluation (S.mapNatTrans A)

/-- Original local cycle isomorphisms and first-component epis earn homology transport. -/
theorem indexTransformation_homologyMap_isIso_of_cycles
    (hK : ∀ k : K, IsIso (cyclesMap (S.mapNatTrans (aₖ k))))
    (h₁ : ∀ k : K, Epi (S.X₁.map (a.app k))) :
    IsIso (homologyMap (S.mapNatTrans A)) := by
  apply (indexTransformation_homologyMap_isIso_iff a S).mpr
  intro k
  exact isIso_homologyMap_of_isIso_cyclesMap_of_epi
    (hK k) (h₁ k)

/-- Original local opcycle isomorphisms and third-component monos earn the dual transport. -/
theorem indexTransformation_homologyMap_isIso_of_opcycles
    (hQ : ∀ k : K, IsIso (opcyclesMap (S.mapNatTrans (aₖ k))))
    (h₃ : ∀ k : K, Mono (S.X₃.map (a.app k))) :
    IsIso (homologyMap (S.mapNatTrans A)) := by
  apply (indexTransformation_homologyMap_isIso_iff a S).mpr
  intro k
  exact isIso_homologyMap_of_isIso_opcyclesMap_of_mono
    (hQ k) (h₃ k)

end CategoryTheory.ShortComplex
