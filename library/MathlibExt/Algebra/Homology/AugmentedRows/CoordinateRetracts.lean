/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.AugmentedRows.DegreeNaturality

/-!
# Original and target coordinate retracts

The signed cofiber chart gives projections from an augmented total
degree onto the preceding original degree and the target degree. They
retract the corresponding inclusions, kill the other summand, and
their inclusion-projection sum is the identity. These coordinate
projections are natural for compatible augmentation squares.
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
  [∀ n : ℤ, HasBinaryBiproduct ((originalTotal P).X (n - 1)) (A.X n)]

/-- The original projection removes the unit sign from the first cofiber coordinate. -/
def originalRetraction (n : ℤ) :
    (augmentedTotal P A ε hε).X n ⟶ (originalTotal P).X (n - 1) :=
  ((n - 1).negOnePow)⁻¹ •
    (toCofiber P A ε hε n ≫
      HomologicalComplex.homotopyCofiber.fstX (totalAugmentation P A ε hε)
        n (n - 1) (by change (n - 1) + 1 = n; omega))

/-- The target projection is the second coordinate of the cofiber chart. -/
def targetRetraction (n : ℤ) : (augmentedTotal P A ε hε).X n ⟶ A.X n :=
  toCofiber P A ε hε n ≫
    HomologicalComplex.homotopyCofiber.sndX (totalAugmentation P A ε hε) n

/-- The original projection retracts the original inclusion. -/
@[reassoc]
theorem originalInclusion_originalRetraction (n : ℤ) :
    originalInclusion P A ε hε n ≫ originalRetraction P A ε hε n = 𝟙 _ := by
  simp only [originalRetraction, CategoryTheory.Linear.comp_units_smul,
    ← Category.assoc, originalInclusion_toCofiber,
    CategoryTheory.Linear.units_smul_comp,
    HomologicalComplex.homotopyCofiber.inlX_fstX, smul_smul, inv_mul_cancel, one_smul]

/-- The target projection kills the original inclusion. -/
@[reassoc]
theorem originalInclusion_targetRetraction (n : ℤ) :
    originalInclusion P A ε hε n ≫ targetRetraction P A ε hε n = 0 := by
  simp only [targetRetraction, ← Category.assoc, originalInclusion_toCofiber,
    CategoryTheory.Linear.units_smul_comp,
    HomologicalComplex.homotopyCofiber.inlX_sndX, smul_zero]

/-- The original projection kills the target inclusion. -/
@[reassoc]
theorem targetInclusion_originalRetraction (n : ℤ) :
    targetInclusion P A ε hε n ≫ originalRetraction P A ε hε n = 0 := by
  simp only [originalRetraction, CategoryTheory.Linear.comp_units_smul,
    ← Category.assoc, targetInclusion_toCofiber,
    HomologicalComplex.homotopyCofiber.inrX_fstX, smul_zero]

/-- The target projection retracts the target inclusion. -/
@[reassoc]
theorem targetInclusion_targetRetraction (n : ℤ) :
    targetInclusion P A ε hε n ≫ targetRetraction P A ε hε n = 𝟙 _ := by
  simp only [targetRetraction, ← Category.assoc, targetInclusion_toCofiber,
    HomologicalComplex.homotopyCofiber.inrX_sndX]

/-- The two coordinate projection-inclusion composites sum to the identity. -/
theorem coordinateRetractions_total (n : ℤ) :
    originalRetraction P A ε hε n ≫ originalInclusion P A ε hε n +
        targetRetraction P A ε hε n ≫ targetInclusion P A ε hε n = 𝟙 _ := by
  have h := toCofiber_fromCofiber P A ε hε n
  dsimp only [fromCofiber] at h
  simpa only [originalRetraction, targetRetraction, Preadditive.comp_add,
    Category.assoc, CategoryTheory.Linear.comp_units_smul,
    CategoryTheory.Linear.units_smul_comp] using h

/-- Maps from an augmented degree are determined by the original and target inclusions. -/
theorem augmentedDegree_hom_ext (n : ℤ) {X : C}
    (f g : (augmentedTotal P A ε hε).X n ⟶ X)
    (hU : originalInclusion P A ε hε n ≫ f = originalInclusion P A ε hε n ≫ g)
    (hV : targetInclusion P A ε hε n ≫ f = targetInclusion P A ε hε n ≫ g) : f = g := by
  calc
    f = 𝟙 _ ≫ f := (Category.id_comp f).symm
    _ = (originalRetraction P A ε hε n ≫ originalInclusion P A ε hε n +
        targetRetraction P A ε hε n ≫ targetInclusion P A ε hε n) ≫ f := by
      rw [coordinateRetractions_total]
    _ = (originalRetraction P A ε hε n ≫ originalInclusion P A ε hε n +
        targetRetraction P A ε hε n ≫ targetInclusion P A ε hε n) ≫ g := by
      simp only [Preadditive.add_comp, Category.assoc, hU, hV]
    _ = g := by rw [coordinateRetractions_total, Category.id_comp]

variable {P A ε hε}
  {Q : ChainComplex (ChainComplex C ℤ) ℕ} {B : ChainComplex C ℤ}
  {δ : Q.X 0 ⟶ B} {hδ : Q.d 1 0 ≫ δ = 0}
  [(originalBicomplex Q).HasTotal (ComplexShape.down ℤ)]
  [∀ n : ℤ, HasBinaryBiproduct ((originalTotal Q).X (n - 1)) (B.X n)]

/-- The original projection is natural under compatible augmentation squares. -/
@[reassoc]
theorem originalRetraction_naturality (u : P ⟶ Q) (v : A ⟶ B)
    (w : u.f 0 ≫ δ = ε ≫ v) (n : ℤ) :
    (augmentedTotalMap (hε := hε) (hδ := hδ) u v w).f n ≫
        originalRetraction Q B δ hδ n =
      originalRetraction P A ε hε n ≫ (originalTotalMap u).f (n - 1) := by
  apply augmentedDegree_hom_ext P A ε hε n
  · simp only [Category.assoc, ← originalInclusion_naturality_assoc,
      originalInclusion_originalRetraction, originalInclusion_originalRetraction_assoc,
      Category.comp_id, Category.id_comp]
  · simp only [Category.assoc, ← targetInclusion_naturality_assoc,
      targetInclusion_originalRetraction, targetInclusion_originalRetraction_assoc,
      comp_zero, zero_comp]

/-- The target projection is natural under compatible augmentation squares. -/
@[reassoc]
theorem targetRetraction_naturality (u : P ⟶ Q) (v : A ⟶ B)
    (w : u.f 0 ≫ δ = ε ≫ v) (n : ℤ) :
    (augmentedTotalMap (hε := hε) (hδ := hδ) u v w).f n ≫ targetRetraction Q B δ hδ n =
      targetRetraction P A ε hε n ≫ v.f n := by
  apply augmentedDegree_hom_ext P A ε hε n
  · simp only [Category.assoc, ← originalInclusion_naturality_assoc,
      originalInclusion_targetRetraction, originalInclusion_targetRetraction_assoc,
      comp_zero, zero_comp]
  · simp only [Category.assoc, ← targetInclusion_naturality_assoc,
      targetInclusion_targetRetraction, targetInclusion_targetRetraction_assoc,
      Category.comp_id, Category.id_comp]

end HomologicalComplex₂.NatRowAugmentation
