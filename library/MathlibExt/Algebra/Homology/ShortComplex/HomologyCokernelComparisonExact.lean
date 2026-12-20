/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.HomologyCokernelComparison
public import MathlibExt.Algebra.Homology.Functor

/-!
# Compatibility with the native exact-functor homology isomorphism

The local cokernel comparison agrees with the inverse native homology
isomorphism whenever the coefficient functor is exact. The cycle equality
uses the native inclusion characteristic. The homology equality reuses the
existing MathlibExt projection characteristic, so the original exact-functor
comparison remains the owner of its isomorphism data.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (S : ShortComplex C) (F : C ⥤ D) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- For exact coefficients, the general cycle comparison is the inverse native cycle iso. -/
lemma homologyCyclesComparison_eq_mapCyclesIso_inv :
    homologyCyclesComparison S F = (S.mapCyclesIso F).inv := by
  apply (S.map F).cycles_ext
  rw [homologyCyclesComparison_i, ← mapCyclesIso_hom_iCycles,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The inverse native homology iso has the general comparison's projection characteristic. -/
@[reassoc]
lemma map_homologyπ_mapHomologyIso_inv :
    F.map S.homologyπ ≫ (S.mapHomologyIso F).inv =
      (S.mapCyclesIso F).inv ≫ (S.map F).homologyπ := by
  calc
    _ = (S.mapCyclesIso F).inv ≫
        ((S.mapCyclesIso F).hom ≫ F.map S.homologyπ) ≫ (S.mapHomologyIso F).inv := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = (S.mapCyclesIso F).inv ≫
        ((S.map F).homologyπ ≫ (S.mapHomologyIso F).hom) ≫
          (S.mapHomologyIso F).inv := by
      rw [← homologyπ_comp_mapHomologyIso_hom]
    _ = _ := by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The general comparison retains the inverse native homology iso for exact coefficients. -/
lemma homologyCokernelComparison_eq_mapHomologyIso_inv :
    homologyCokernelComparison S F = (S.mapHomologyIso F).inv := by
  symm
  apply homologyCokernelComparison_unique S F
  rw [map_homologyπ_mapHomologyIso_inv, homologyCyclesComparison_eq_mapCyclesIso_inv]

/-- Invertibility for exact coefficients is earned from the existing native isomorphism. -/
lemma homologyCokernelComparison_isIso_of_exact :
    IsIso (homologyCokernelComparison S F) := by
  rw [homologyCokernelComparison_eq_mapHomologyIso_inv S F]
  infer_instance

/-- The inverse of the general comparison is the original native homology iso homomorphism. -/
lemma inv_homologyCokernelComparison_of_exact :
    letI := homologyCokernelComparison_isIso_of_exact S F
    inv (homologyCokernelComparison S F) = (S.mapHomologyIso F).hom := by
  letI := homologyCokernelComparison_isIso_of_exact S F
  apply (cancel_mono (homologyCokernelComparison S F)).mp
  rw [IsIso.inv_hom_id, homologyCokernelComparison_eq_mapHomologyIso_inv S F,
    Iso.hom_inv_id]

/-- The actual native homology iso cancels the general comparison on the target side. -/
@[reassoc (attr := simp)]
lemma homologyCokernelComparison_mapHomologyIso_hom :
    homologyCokernelComparison S F ≫ (S.mapHomologyIso F).hom = 𝟙 _ := by
  rw [homologyCokernelComparison_eq_mapHomologyIso_inv S F, Iso.inv_hom_id]

/-- The same original iso cancels on the source side, without new isomorphism data. -/
@[reassoc (attr := simp)]
lemma mapHomologyIso_hom_homologyCokernelComparison :
    (S.mapHomologyIso F).hom ≫ homologyCokernelComparison S F = 𝟙 _ := by
  rw [homologyCokernelComparison_eq_mapHomologyIso_inv S F, Iso.hom_inv_id]

end CategoryTheory.ShortComplex
