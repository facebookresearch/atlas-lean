/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.AugmentedRows.TotalExistence
public import MathlibExt.Algebra.Homology.BicomplexTotalAugmentationInt
public import Mathlib.Algebra.Homology.HomotopyCofiber

/-!
# The total augmentation of a natural-number row complex

The row-zero augmentation is transported through extension by zero.
Its primitive boundary condition is the original augmentation condition.
The integer total-augmentation constructor gives the corresponding chain map.
Its homotopy cofiber exists from the same diagonal binary biproducts.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex₂.NatRowAugmentation

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  (P : ChainComplex (ChainComplex C ℤ) ℕ) (A : ChainComplex C ℤ)
  (ε : P.X 0 ⟶ A) (hε : P.d 1 0 ≫ ε = 0)
  [(originalBicomplex P).HasTotal (ComplexShape.down ℤ)]

/-- The row-zero map of the extended original bicomplex. -/
def rowZeroAugmentation : (originalBicomplex P).flip.X 0 ⟶ A :=
  (P.extendXIso ComplexShape.embeddingDownNatToInt (rfl : (0 : ℤ) = 0)).hom ≫ ε

include hε in
/-- Extension transports the original augmentation boundary condition. -/
theorem rowZeroAugmentation_boundary :
    (originalBicomplex P).flip.d 1 0 ≫ rowZeroAugmentation P A ε = 0 := by
  change (P.extend ComplexShape.embeddingDownNatToInt).d 1 0 ≫
    (P.extendXIso ComplexShape.embeddingDownNatToInt (rfl : (0 : ℤ) = 0)).hom ≫ ε = 0
  rw [P.extend_d_eq ComplexShape.embeddingDownNatToInt
    (rfl : (1 : ℤ) = 1) (rfl : (0 : ℤ) = 0)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [hε, comp_zero]

/-- The chain map obtained by the integer total-augmentation constructor. -/
def totalAugmentation : originalTotal P ⟶ A :=
  (originalBicomplex P).totalAugmentationDownInt A (rowZeroAugmentation P A ε) (by
    intro p
    exact congrArg (fun f : (originalBicomplex P).flip.X 1 ⟶ A => f.f p)
      (rowZeroAugmentation_boundary P A ε hε))

/-- The total augmentation has the integer row-zero component map. -/
@[simp] theorem totalAugmentation_f (n : ℤ) :
    (totalAugmentation P A ε hε).f n =
      (originalBicomplex P).totalAugmentationComponentDownInt A
        (rowZeroAugmentation P A ε) n := rfl

/-- The zeroth original row reads the supplied augmentation in each horizontal degree. -/
@[reassoc]
theorem original_zero_totalAugmentation (p : ℤ) :
    (originalBicomplex P).ιTotal (ComplexShape.down ℤ) p 0 p (by simp) ≫
        (totalAugmentation P A ε hε).f p =
      (originalPointIso P p 0).hom ≫ ε.f p := by
  rw [totalAugmentation_f, HomologicalComplex₂.ι_totalAugmentationComponentDownInt_zero]
  rfl

/-- Every nonzero original row is killed by the total augmentation. -/
@[reassoc]
theorem original_nonzero_totalAugmentation (p q : ℤ) (hq : q ≠ 0) :
    (originalBicomplex P).ιTotal (ComplexShape.down ℤ) p q (p + q) rfl ≫
        (totalAugmentation P A ε hε).f (p + q) = 0 := by
  rw [totalAugmentation_f]
  exact HomologicalComplex₂.ι_totalAugmentationComponentDownInt_ne_zero
    (originalBicomplex P) A (rowZeroAugmentation P A ε) p q (p + q) rfl hq

variable [∀ n : ℤ, HasBinaryBiproduct ((originalTotal P).X (n - 1)) (A.X n)]

/-- The total augmentation has its cofiber using the supplied degreewise binary biproducts. -/
instance totalAugmentation_hasHomotopyCofiber :
    HomologicalComplex.HasHomotopyCofiber (totalAugmentation P A ε hε) where
  hasBinaryBiproduct i j hij := by
    have hj : j = i - 1 := by
      change j + 1 = i at hij
      omega
    subst j
    infer_instance

/-- The homotopy cofiber of the constructed total augmentation. -/
abbrev totalCofiber : ChainComplex C ℤ :=
  HomologicalComplex.homotopyCofiber (totalAugmentation P A ε hε)

end HomologicalComplex₂.NatRowAugmentation
