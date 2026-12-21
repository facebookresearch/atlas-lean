/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.TensorSignsUpNat
public import MathlibExt.Algebra.Homology.TensorHomFunctoriality
public import MathlibExt.CategoryTheory.DGSource.CochainBifunctor
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Tactic.NormNum

/-!
# A negative differential in a nonnegative tensor complex

Tensor the single copy of `ℤ` in degree one with the two-term complex
`ℤ --id→ ℤ` in degrees zero and one. Its `(1,0)` summand has differential minus the
`(1,1)` summand. The displayed pure tensor has target coordinate `-1`, so neither the
sign nor the differential can disappear through a zero-object calculation.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex
open scoped TensorProduct ZeroObject

namespace TensorUpNatSignedTests

private abbrev C := ModuleCat ℤ
private abbrev shape := ComplexShape.up ℕ
private abbrev Z := ModuleCat.of ℤ ℤ
private abbrev oneTerm : CochainComplex C ℕ := (HomologicalComplex.single C shape 1).obj Z

private def twoTermObj : ℕ → C
  | 0 => Z
  | 1 => Z
  | _ + 2 => 0

private def twoTermDifferential : ∀ n, twoTermObj n ⟶ twoTermObj (n + 1)
  | 0 => 𝟙 Z
  | _ + 1 => 0

private abbrev twoTerm : CochainComplex C ℕ :=
  CochainComplex.of twoTermObj twoTermDifferential (by
    intro n
    cases n with
    | zero => exact comp_zero
    | succ n => exact zero_comp)

private abbrev total := HomologicalComplex.tensorObj oneTerm twoTerm

private def firstOne : oneTerm.X 1 := by
  change ℤ
  exact 1

private def secondZeroOne : twoTerm.X 0 := by
  change ℤ
  exact 1

private def secondOneOne : twoTerm.X 1 := by
  change ℤ
  exact 1

private lemma twoTerm_d_zero_one : twoTerm.d 0 1 = 𝟙 Z :=
  CochainComplex.of_d twoTermObj twoTermDifferential (0 : ℕ)

private lemma signed_summand_d :
    ιTensorObj oneTerm twoTerm 1 0 1 (by decide) ≫ total.d 1 2 =
      -ιTensorObj oneTerm twoTerm 1 1 2 (by decide) := by
  change ιMapBifunctor oneTerm twoTerm (curriedTensor C) shape 1 0 1 (by decide) ≫
      (mapBifunctor oneTerm twoTerm (curriedTensor C) shape).d 1 2 = _
  rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂]
  rw [mapBifunctor.d₁_eq oneTerm twoTerm (curriedTensor C) shape
    (by rfl : shape.Rel 1 2) 0 2 (by rfl)]
  simp only [HomologicalComplex.single_obj_d, Functor.map_zero, NatTrans.app_zero,
    zero_comp, smul_zero, zero_add]
  rw [mapBifunctor.d₂_eq oneTerm twoTerm (curriedTensor C) shape
    1 (by rfl : shape.Rel 0 1) 2 (by rfl)]
  erw [twoTerm_d_zero_one, CategoryTheory.Functor.map_id, Category.id_comp]
  have hsign : ComplexShape.ε₂ shape shape shape (1, 0) = (-1 : ℤˣ) := rfl
  rw [hsign]
  change (-1 : ℤ) • ιTensorObj oneTerm twoTerm 1 1 2 (by decide) = _
  simpa only [neg_zsmul, one_zsmul]

private def coordinatePiece (i j : ℕ)
    (h : ComplexShape.π shape shape shape (i, j) = 2) :
    (oneTerm.X i ⊗ twoTerm.X j) ⟶ Z := by
  by_cases hi : i = 1
  · subst i
    have hj : j = 1 := by
      change 1 + j = 2 at h
      omega
    subst j
    exact ModuleCat.ofHom (TensorProduct.lid ℤ ℤ).toLinearMap
  · exact 0

private def coordinate : total.X 2 ⟶ Z :=
  mapBifunctorDesc coordinatePiece

private lemma target_coordinate :
    coordinate.hom
      ((ιTensorObj oneTerm twoTerm 1 1 2 (by decide)).hom
        (firstOne ⊗ₜ[ℤ] secondOneOne)) = 1 := by
  have hMorph :
      ιTensorObj oneTerm twoTerm 1 1 2 (by decide) ≫ coordinate =
        coordinatePiece 1 1 (by decide) := by
    exact ι_mapBifunctorDesc (K₁ := oneTerm) (K₂ := twoTerm)
      (F := curriedTensor C) (c := shape) (A := Z) (j := 2)
      coordinatePiece 1 1
      (by decide : ComplexShape.π shape shape shape (1, 1) = 2)
  have h := congrArg
    (fun f : (oneTerm.X 1 ⊗ twoTerm.X 1) ⟶ Z =>
      f.hom (firstOne ⊗ₜ[ℤ] secondOneOne)) hMorph
  change coordinate.hom
      ((ιTensorObj oneTerm twoTerm 1 1 2 (by decide)).hom
        (firstOne ⊗ₜ[ℤ] secondOneOne)) = _ at h
  have hPiece : (coordinatePiece 1 1 (by decide)).hom
      (firstOne ⊗ₜ[ℤ] secondOneOne) = (1 : ℤ) := by
    change (TensorProduct.lid ℤ ℤ) ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)) = (1 : ℤ)
    simpa only [one_smul] using TensorProduct.lid_tmul (1 : ℤ) (1 : ℤ)
  exact h.trans hPiece

private def sourcePoint : total.X 1 :=
  (ιTensorObj oneTerm twoTerm 1 0 1 (by decide)).hom
    (firstOne ⊗ₜ[ℤ] secondZeroOne)

private lemma sourcePoint_d : total.d 1 2 sourcePoint =
    -(ιTensorObj oneTerm twoTerm 1 1 2 (by decide)).hom
      (firstOne ⊗ₜ[ℤ] secondOneOne) := by
  change (ιTensorObj oneTerm twoTerm 1 0 1 (by decide) ≫ total.d 1 2).hom
      (firstOne ⊗ₜ[ℤ] secondZeroOne) =
    -(ιTensorObj oneTerm twoTerm 1 1 2 (by decide)).hom
      (firstOne ⊗ₜ[ℤ] secondOneOne)
  rw [signed_summand_d]
  rfl

example : coordinate.hom (total.d 1 2 sourcePoint) = -1 := by
  rw [sourcePoint_d, map_neg, target_coordinate]

example : total.d 1 2 sourcePoint ≠ 0 := by
  intro h
  have hc := congrArg coordinate.hom h
  rw [sourcePoint_d, map_neg, target_coordinate, map_zero] at hc
  norm_num at hc

example : HomologicalComplex.tensorHom (𝟙 oneTerm) (𝟙 twoTerm) = 𝟙 total :=
  mapBifunctorMap_id (curriedTensor C) shape oneTerm twoTerm

end TensorUpNatSignedTests
