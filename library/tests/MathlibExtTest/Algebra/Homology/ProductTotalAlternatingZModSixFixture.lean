/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.CategoryTheory.Limits.Opposites
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic

/-!
# An alternating residue resolution in every first degree

The nonnegative cochain complex has module ℤ/6 in each degree and alternates
multiplication by 3 and 2. Its extension to integer degrees is zero in
negative resolution degree. Repeating its opposite in every first degree,
with zero horizontal differentials, gives an integer bicomplex whose first
degree has no support bound. The ordinary diagonal coproducts of the opposite
module category provide its native total complex.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape

namespace MathlibExtTest.ProductTotalUnboundedZModSix

abbrev C := ModuleCat.{0} ℤ
abbrev R := ZMod 6
abbrev A : C := ModuleCat.of ℤ R

/-- The original scalar map on the residue module. -/
def residueMap (n : ℕ) : A ⟶ A := n • 𝟙 A

theorem residueMap_apply (n : ℕ) (x : R) : residueMap n x = n • x := rfl

theorem residueMap_comp (m n : ℕ) : residueMap m ≫ residueMap n = residueMap (n * m) := by
  simp only [residueMap, Preadditive.nsmul_comp, Preadditive.comp_nsmul,
    Category.id_comp, Category.comp_id, smul_smul, Nat.mul_comm]

theorem residueMap_six : residueMap 6 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (6 : ℕ) • x = (0 : R)
  norm_num [nsmul_eq_mul]

theorem three_comp_two : residueMap 3 ≫ residueMap 2 = 0 := by
  rw [residueMap_comp, residueMap_six]

theorem two_comp_three : residueMap 2 ≫ residueMap 3 = 0 := by
  rw [residueMap_comp, residueMap_six]

/-- Even resolution steps multiply by 3 and odd steps multiply by 2. -/
def resolutionDifferential (n : ℕ) : A ⟶ A :=
  if n % 2 = 0 then residueMap 3 else residueMap 2

theorem resolutionDifferential_square (n : ℕ) :
    resolutionDifferential n ≫ resolutionDifferential (n + 1) = 0 := by
  by_cases h : n % 2 = 0
  · have hs : (n + 1) % 2 ≠ 0 := by omega
    simp only [resolutionDifferential, if_pos h, if_neg hs, three_comp_two]
  · have hs : (n + 1) % 2 = 0 := by omega
    simp only [resolutionDifferential, if_neg h, if_pos hs, two_comp_three]

/-- The actual nonnegative cochain resolution. -/
def resolutionNat : CochainComplex C ℕ :=
  CochainComplex.of (fun _ => A) resolutionDifferential resolutionDifferential_square

theorem resolutionNat_d (n : ℕ) :
    resolutionNat.d n (n + 1) = resolutionDifferential n := by
  simp only [resolutionNat, CochainComplex.of_d]

/-- Extension by zero retains every original nonnegative resolution term. -/
def resolutionInt : CochainComplex C ℤ := resolutionNat.extend embeddingUpNat

def resolutionCellIso (r : ℕ) : resolutionInt.X (r : ℤ) ≅ A :=
  resolutionNat.extendXIso embeddingUpNat (i := r) rfl

theorem resolutionInt_d (r : ℕ) :
    (resolutionCellIso r).inv ≫ resolutionInt.d (r : ℤ) ((r + 1 : ℕ) : ℤ) ≫
        (resolutionCellIso (r + 1)).hom = resolutionDifferential r := by
  have h := resolutionNat.extend_d_eq embeddingUpNat (i := r) (j := r + 1) rfl rfl
  rw [h]
  simp only [resolutionCellIso, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id, resolutionNat_d]

theorem resolutionInt_negative (q : ℤ) (hq : q < 0) : IsZero (resolutionInt.X q) := by
  exact resolutionNat.isZero_extend_X embeddingUpNat q (by
    intro r
    change (r : ℤ) ≠ q
    omega)

/-- The same original resolution, with chain variance in the opposite category. -/
def opResolution : ChainComplex Cᵒᵖ ℤ := resolutionInt.op

/-- Every integer first degree contains the same original opposite resolution. -/
def grid : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ) where
  X _ := opResolution
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp only [zero_comp]

theorem grid_horizontal_zero (i j : ℤ) : grid.d i j = 0 := rfl

theorem grid_negative_second (p q : ℤ) (hq : q < 0) : IsZero ((grid.X p).X q) :=
  (resolutionInt_negative q hq).op

/-- Completeness of the module category gives actual opposite-category colimits. -/
instance opModules_hasColimits : HasColimitsOfSize.{0, 0} Cᵒᵖ := by infer_instance

/-- Native total existence uses the ordinary coproduct on each original diagonal. -/
instance grid_hasTotal : grid.HasTotal (.down ℤ) := by
  change ∀ n : ℤ, HasCoproduct
    (grid.toGradedObject.mapObjFun (ComplexShape.π (.down ℤ) (.down ℤ) (.down ℤ)) n)
  intro n
  infer_instance

end MathlibExtTest.ProductTotalUnboundedZModSix
