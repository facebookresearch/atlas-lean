/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Square.Biproducts
public import Mathlib.CategoryTheory.Preadditive.Mat
public import Mathlib.Tactic

/-!
# Integer matrix controls for cofiber square maps

The native category of finite matrices over the one-object integer category
is preadditive and has finite biproducts. Scalar two is monic and epic.
The all-shape cofiber functor retains a nonzero scalar-two map on a native
cofiber, detected through its original target coordinate.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w

namespace MathlibExtTest.CofiberSquareMatrixControls

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open HomologicalComplex.CofiberSquare

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- The native preadditive integer matrix category. -/
abbrev C := Mat_ (SingleObj ℤᵐᵒᵖ)

/-- The native rank-one matrix object. -/
abbrev Z : C :=
  (Mat_.embedding (SingleObj ℤᵐᵒᵖ)).obj (SingleObj.star ℤᵐᵒᵖ)

/-- The actual scalar-two endomorphism on the rank-one integer object. -/
def two : Z ⟶ Z := (2 : ℤ) • 𝟙 Z

/-- Its rank-one entry makes scalar two nonzero. -/
theorem two_nonzero : two ≠ 0 := by
  intro h
  have h' : (𝟙 Z + 𝟙 Z : Z ⟶ Z) = 0 := by
    simpa only [two, two_smul] using h
  have he := congrArg (fun f : Z ⟶ Z => f PUnit.unit PUnit.unit) h'
  change (1 : ℤᵐᵒᵖ) + 1 = 0 at he
  have hu := congrArg MulOpposite.unop he
  change (1 : ℤ) + 1 = 0 at hu
  norm_num at hu

/-- Entrywise integer cancellation makes the original scalar two monic. -/
instance two_mono : Mono two where
  right_cancellation := by
    intro M f g h
    simp only [two, Preadditive.comp_zsmul, Category.comp_id, two_smul] at h
    apply Mat_.hom_ext
    intro i j
    have he := congrArg (fun m : M ⟶ Z => m i j) h
    change f i j + f i j = g i j + g i j at he
    have hu := congrArg MulOpposite.unop he
    change MulOpposite.unop (f i j) + MulOpposite.unop (f i j) =
      MulOpposite.unop (g i j) + MulOpposite.unop (g i j) at hu
    apply MulOpposite.unop_injective
    omega

/-- The same entrywise integer cancellation makes scalar two epic. -/
instance two_epi : Epi two where
  left_cancellation := by
    intro M f g h
    simp only [two, Preadditive.zsmul_comp, Category.id_comp, two_smul] at h
    apply Mat_.hom_ext
    intro i j
    have he := congrArg (fun m : Z ⟶ M => m i j) h
    change f i j + f i j = g i j + g i j at he
    have hu := congrArg MulOpposite.unop he
    change MulOpposite.unop (f i j) + MulOpposite.unop (f i j) =
      MulOpposite.unop (g i j) + MulOpposite.unop (g i j) at hu
    apply MulOpposite.unop_injective
    omega

/-- A constant native complex with its actual zero differentials. -/
def zeroComplex {ι : Type w} (c : ComplexShape ι) (M : C) : HomologicalComplex C c where
  X _ := M
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

/-- The integer rank-one zero-differential chain complex. -/
abbrev K : ChainComplex C ℤ := zeroComplex (ComplexShape.down ℤ) Z

/-- The actual zero arrow on this complex. -/
def φ : K ⟶ K := 0

/-- The original scalar-two square on the zero arrow. -/
def squareTwo : Arrow.mk φ ⟶ Arrow.mk φ := (2 : ℤ) • 𝟙 _

/-- The square induces the original scalar-two cofiber endomorphism. -/
def squareTwoMap : homotopyCofiber φ ⟶ homotopyCofiber φ := mapSquare φ φ squareTwo

/-- Additivity identifies the constructed map with scalar two on the native cofiber. -/
theorem squareTwoMap_eq_scalar : squareTwoMap = (2 : ℤ) • 𝟙 (homotopyCofiber φ) := by
  simpa only [squareTwoMap, squareTwo, mapSquare_id] using
    (mapSquare_zsmul φ φ (2 : ℤ) (𝟙 (Arrow.mk φ)))

/-- The actual target-coordinate readout is the original scalar-two map. -/
theorem squareTwoMap_target_readout :
    (homotopyCofiber.inrX φ 0 ≫ squareTwoMap.f 0) ≫ homotopyCofiber.sndX φ 0 = two := by
  unfold squareTwoMap
  rw [inrX_mapSquare]
  change (((2 : ℤ) • 𝟙 Z) ≫ homotopyCofiber.inrX φ 0) ≫
      homotopyCofiber.sndX φ 0 = two
  rw [Category.assoc, homotopyCofiber.inrX_sndX, Category.comp_id]
  rfl

/-- The original integer cofiber square map is nonzero. -/
theorem squareTwoMap_nonzero : squareTwoMap ≠ 0 := by
  intro h
  have he := congrArg (fun f : homotopyCofiber φ ⟶ homotopyCofiber φ =>
    (homotopyCofiber.inrX φ 0 ≫ f.f 0) ≫ homotopyCofiber.sndX φ 0) h
  rw [squareTwoMap_target_readout] at he
  have ht : two = 0 := by simpa only [Limits.comp_zero, Limits.zero_comp] using he
  exact two_nonzero ht

/-- The identity cofiber square is the native identity in this matrix category. -/
theorem identity_square : mapSquare φ φ (𝟙 (Arrow.mk φ)) = 𝟙 (homotopyCofiber φ) :=
  mapSquare_id φ

/-- The scalar-two square composes to the original scalar-four cofiber map. -/
theorem squareTwoMap_comp : squareTwoMap ≫ squareTwoMap = (4 : ℤ) • 𝟙 (homotopyCofiber φ) := by
  rw [squareTwoMap_eq_scalar]
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, smul_smul]
  norm_num

end MathlibExtTest.CofiberSquareMatrixControls
