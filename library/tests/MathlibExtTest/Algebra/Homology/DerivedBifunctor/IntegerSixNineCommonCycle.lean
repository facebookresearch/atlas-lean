/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.ProjectiveBifunctorBalanceExactness
public import MathlibExtTest.Algebra.Homology.DerivedBifunctor.IntegerCyclicPresentations
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.Tactic.Ring

/-!
# The integral six-nine common-total cycle

The two projective presentations give the native tensor total.
The integer coordinates `(3, -2)` are inserted through its degree-one
coprojections before any homology reader is chosen. The native total
differential sends them to `6 * 3 + 9 * (-2) = 0`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open scoped TensorProduct

namespace MathlibExtTest.DerivedBifunctor.IntegerSixNine

abbrev shape := ComplexShape.down ℕ
abbrev F : C ⥤ C ⥤ C := ModuleCat.tensorBifunctorAt ℤ
abbrev B := F.projectiveResolutionBifunctorBicomplex P Q
abbrev commonTotal := F.projectiveResolutionBifunctorTotal P Q

local instance (D : HomologicalComplex₂ C shape shape) : D.HasTotal shape :=
  HomologicalComplex₂.hasTotalDownNat D

def firstTermMap (a : ℤ) : integral ⟶ (B.X 1).X 0 :=
  ModuleCat.ofHom (TensorProduct.mk ℤ ℤ ℤ a)

def secondTermMap (a : ℤ) : integral ⟶ (B.X 0).X 1 :=
  ModuleCat.ofHom (TensorProduct.mk ℤ ℤ ℤ a)

def rawCycleMap : integral ⟶ commonTotal.X 1 :=
  firstTermMap 3 ≫ B.ιTotal shape 1 0 1 rfl +
    secondTermMap (-2) ≫ B.ιTotal shape 0 1 1 rfl

lemma firstCoprojection_d :
    B.ιTotal shape 1 0 1 rfl ≫ commonTotal.d 1 0 =
      (B.d 1 0).f 0 ≫ B.ιTotal shape 0 0 0 rfl := by
  change B.ιTotal shape 1 0 1 rfl ≫
    (B.D₁ shape 1 0 + B.D₂ shape 1 0) = _
  rw [comp_add, B.ι_D₁, B.ι_D₂,
    B.d₂_eq_zero shape 1 0 0 (by simp [ComplexShape.down_Rel]),
    B.d₁_eq shape (show shape.Rel 1 0 from rfl) 0 0 rfl]
  change (1 : ℤˣ) • ((B.d 1 0).f 0 ≫ B.ιTotal shape 0 0 0 rfl) + 0 = _
  simp only [one_smul, add_zero]

lemma secondCoprojection_d :
    B.ιTotal shape 0 1 1 rfl ≫ commonTotal.d 1 0 =
      (B.X 0).d 1 0 ≫ B.ιTotal shape 0 0 0 rfl := by
  change B.ιTotal shape 0 1 1 rfl ≫
    (B.D₁ shape 1 0 + B.D₂ shape 1 0) = _
  rw [comp_add, B.ι_D₁, B.ι_D₂,
    B.d₁_eq_zero shape 0 1 0 (by simp [ComplexShape.down_Rel]),
    B.d₂_eq shape 0 (show shape.Rel 1 0 from rfl) 0 rfl]
  change 0 + (1 : ℤˣ) • ((B.X 0).d 1 0 ≫ B.ιTotal shape 0 0 0 rfl) = _
  simp only [one_smul, zero_add]

lemma component_sum_zero :
    firstTermMap 3 ≫ (B.d 1 0).f 0 + secondTermMap (-2) ≫ (B.X 0).d 1 0 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change ((6 : ℤ) • (3 : ℤ)) ⊗ₜ[ℤ] z +
    (-2 : ℤ) ⊗ₜ[ℤ] ((9 : ℤ) • z) = 0
  apply (TensorProduct.lid ℤ ℤ).injective
  simp only [map_add, map_zero, TensorProduct.lid_tmul, smul_eq_mul]
  ring

lemma rawCycleMap_d : rawCycleMap ≫ commonTotal.d 1 0 = 0 := by
  let left : integral ⟶ commonTotal.X 1 := firstTermMap 3 ≫ B.ιTotal shape 1 0 1 rfl
  let right : integral ⟶ commonTotal.X 1 := secondTermMap (-2) ≫ B.ιTotal shape 0 1 1 rfl
  let differential : commonTotal.X 1 ⟶ commonTotal.X 0 := commonTotal.d 1 0
  let injection : (B.X 0).X 0 ⟶ commonTotal.X 0 := B.ιTotal shape 0 0 0 rfl
  let firstBoundary : integral ⟶ (B.X 0).X 0 := firstTermMap 3 ≫ (B.d 1 0).f 0
  let secondBoundary : integral ⟶ (B.X 0).X 0 := secondTermMap (-2) ≫ (B.X 0).d 1 0
  change (left + right) ≫ differential = 0
  have hleft : left ≫ differential = firstBoundary ≫ injection := by
    change (firstTermMap 3 ≫ B.ιTotal shape 1 0 1 rfl) ≫ differential =
      (firstTermMap 3 ≫ (B.d 1 0).f 0) ≫ injection
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun f : (B.X 1).X 0 ⟶ commonTotal.X 0 => firstTermMap 3 ≫ f)
        firstCoprojection_d).trans (Category.assoc _ _ _).symm)
  have hright : right ≫ differential = secondBoundary ≫ injection := by
    change (secondTermMap (-2) ≫ B.ιTotal shape 0 1 1 rfl) ≫ differential =
      (secondTermMap (-2) ≫ (B.X 0).d 1 0) ≫ injection
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun f : (B.X 0).X 1 ⟶ commonTotal.X 0 => secondTermMap (-2) ≫ f)
        secondCoprojection_d).trans (Category.assoc _ _ _).symm)
  have hsum : left ≫ differential + right ≫ differential =
      firstBoundary ≫ injection + secondBoundary ≫ injection :=
    congrArg₂ (fun f g : integral ⟶ commonTotal.X 0 => f + g) hleft hright
  have hzero : firstBoundary + secondBoundary = 0 := component_sum_zero
  exact (add_comp integral (commonTotal.X 1) (commonTotal.X 0) left right differential).trans
    (hsum.trans ((add_comp integral ((B.X 0).X 0) (commonTotal.X 0)
      firstBoundary secondBoundary injection).symm.trans
      ((congrArg (fun f : integral ⟶ (B.X 0).X 0 => f ≫ injection) hzero).trans
        (Limits.HasZeroMorphisms.zero_comp integral injection))))

def commonCycleMap : integral ⟶ commonTotal.cycles 1 :=
  commonTotal.liftCycles rawCycleMap 0 (shape.next_eq' (show shape.Rel 1 0 from rfl))
    rawCycleMap_d

def commonClassMap : integral ⟶ commonTotal.homology 1 :=
  commonCycleMap ≫ commonTotal.homologyπ 1

def commonClass : commonTotal.homology 1 := commonClassMap (1 : ℤ)

end MathlibExtTest.DerivedBifunctor.IntegerSixNine
