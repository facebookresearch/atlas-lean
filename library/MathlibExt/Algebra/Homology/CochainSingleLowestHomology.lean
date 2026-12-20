/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# Cochain maps from a single object to a lowest-degree complex

At the lowest supported degree, homology equals cycles. Its canonical
inverse supplies a cochain map from a single object for each homology map.
The native single homology comparison specifies that map, and homology
therefore detects equality of maps from the single object.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

namespace CochainComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

private lemma homologyProjection_isIso_of_lower_bound
    (K : CochainComplex C ℤ) (n : ℤ) [K.IsStrictlyGE n] :
    IsIso (K.homologyπ n) :=
  K.isIso_homologyπ (n - 1) n (CochainComplex.prev ℤ n)
    ((K.isZero_of_isStrictlyGE n (n - 1) (by omega)).eq_of_src _ _)

/-- The native cycles lift constructs a cochain map from its prescribed lowest homology map. -/
def homFromSingleOfLowestHomology
    (K : CochainComplex C ℤ) (n : ℤ) [K.IsStrictlyGE n]
    (M : C) (f : M ⟶ K.homology n) :
    (HomologicalComplex.single C (ComplexShape.up ℤ) n).obj M ⟶ K := by
  letI : IsIso (K.homologyπ n) := homologyProjection_isIso_of_lower_bound K n
  let e := asIso (K.homologyπ n)
  exact HomologicalComplex.mkHomFromSingle (f ≫ e.inv ≫ K.iCycles n)
    (fun k _ => by simp only [Category.assoc, iCycles_d, comp_zero])

/-- The constructed map has the prescribed native single-homology characteristic. -/
lemma homologyMap_homFromSingleOfLowestHomology
    (K : CochainComplex C ℤ) (n : ℤ) [K.IsStrictlyGE n]
    (M : C) (f : M ⟶ K.homology n) :
    homologyMap (homFromSingleOfLowestHomology K n M f) n =
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) n M).hom ≫ f := by
  letI : IsIso (K.homologyπ n) := homologyProjection_isIso_of_lower_bound K n
  let e := asIso (K.homologyπ n)
  let S := (HomologicalComplex.single C (ComplexShape.up ℤ) n).obj M
  have hc : cyclesMap (homFromSingleOfLowestHomology K n M f) n =
      (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) n M).hom ≫
        f ≫ e.inv := by
    apply (cancel_mono (K.iCycles n)).1
    rw [cyclesMap_i]
    simp only [homFromSingleOfLowestHomology, HomologicalComplex.mkHomFromSingle_f,
      HomologicalComplex.singleObjCyclesSelfIso_hom, Category.assoc]
  apply (cancel_epi (S.homologyπ n)).1
  rw [homologyπ_naturality, hc]
  simp only [Category.assoc, e.inv_hom_id, Category.comp_id,
    HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom_assoc]

/-- Lowest-degree homology detects every map from the same single object. -/
lemma fromSingle_hom_ext_of_homologyMap
    (K : CochainComplex C ℤ) (n : ℤ) [K.IsStrictlyGE n] {M : C}
    {f g : (HomologicalComplex.single C (ComplexShape.up ℤ) n).obj M ⟶ K}
    (w : homologyMap f n = homologyMap g n) : f = g := by
  let S := (HomologicalComplex.single C (ComplexShape.up ℤ) n).obj M
  letI : IsIso (K.homologyπ n) := homologyProjection_isIso_of_lower_bound K n
  letI : IsIso (S.iCycles n) := S.isIso_iCycles n _ rfl rfl
  have hc : cyclesMap f n = cyclesMap g n := by
    apply (cancel_mono (K.homologyπ n)).1
    rw [← homologyπ_naturality, ← homologyπ_naturality, w]
  apply HomologicalComplex.from_single_hom_ext
  apply (cancel_epi (S.iCycles n)).1
  rw [← cyclesMap_i, ← cyclesMap_i, hc]

end CochainComplex
