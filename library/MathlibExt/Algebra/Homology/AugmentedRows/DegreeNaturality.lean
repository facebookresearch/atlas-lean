/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.AugmentedRows.AugmentationNaturality

/-!
# Naturality of augmented-total degree charts

Compatible augmentation squares commute with the unaugmented-row and
target-row inclusions. The cofiber map therefore commutes with the
inverse degree chart, and hence with the forward chart. This is a
degreewise naturality statement for the constructed chain maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex₂.NatRowAugmentation

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {P Q : ChainComplex (ChainComplex C ℤ) ℕ}
  {A B : ChainComplex C ℤ}
  {ε : P.X 0 ⟶ A} {δ : Q.X 0 ⟶ B}
  {hε : P.d 1 0 ≫ ε = 0} {hδ : Q.d 1 0 ≫ δ = 0}
  [(originalBicomplex P).HasTotal (ComplexShape.down ℤ)]
  [(originalBicomplex Q).HasTotal (ComplexShape.down ℤ)]
  [∀ n : ℤ, HasBinaryBiproduct ((originalTotal P).X (n - 1)) (A.X n)]
  [∀ n : ℤ, HasBinaryBiproduct ((originalTotal Q).X (n - 1)) (B.X n)]

/-- A diagonal summand maps by the corresponding augmented bicomplex component. -/
@[reassoc]
theorem augmentedTotalMap_ι (u : P ⟶ Q) (v : A ⟶ B)
    (w : u.f 0 ≫ δ = ε ≫ v) (p q n : ℤ) (hpq : p + q = n) :
    (augmentedBicomplex P A ε hε).ιTotal (ComplexShape.down ℤ) p q n hpq ≫
        (augmentedTotalMap (hε := hε) (hδ := hδ) u v w).f n =
      ((augmentedBicomplexMap (hε := hε) (hδ := hδ) u v w).f p).f q ≫
        (augmentedBicomplex Q B δ hδ).ιTotal (ComplexShape.down ℤ) p q n hpq :=
  HomologicalComplex₂.ιTotal_map
    (φ := augmentedBicomplexMap (hε := hε) (hδ := hδ) u v w)
    (c₁₂ := ComplexShape.down ℤ) p q n hpq

/-- Inverse target coordinates commute with a compatible augmentation square. -/
@[reassoc]
theorem augmentedZeroIso_inv_naturality (u : P ⟶ Q) (v : A ⟶ B)
    (w : u.f 0 ≫ δ = ε ≫ v) (p : ℤ) :
    (augmentedZeroIso P A ε hε p).inv ≫
        ((augmentedBicomplexMap (hε := hε) (hδ := hδ) u v w).f p).f 0 =
      v.f p ≫ (augmentedZeroIso Q B δ hδ p).inv := by
  apply (cancel_mono (augmentedZeroIso Q B δ hδ p).hom).1
  simp only [Category.assoc, augmentedZeroIso_naturality, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- Inverse positive-row coordinates commute with the unaugmented row map. -/
@[reassoc]
theorem augmentedOriginalIso_inv_naturality (u : P ⟶ Q) (v : A ⟶ B)
    (w : u.f 0 ≫ δ = ε ≫ v) (p : ℤ) (m : ℕ) :
    (augmentedOriginalIso P A ε hε p m).inv ≫
        ((augmentedBicomplexMap (hε := hε) (hδ := hδ) u v w).f p).f
          ((m + 1 : ℕ) : ℤ) =
      ((originalBicomplexMap u).f p).f (m : ℤ) ≫
        (augmentedOriginalIso Q B δ hδ p m).inv := by
  apply (cancel_mono (augmentedOriginalIso Q B δ hδ p m).hom).1
  simp only [Category.assoc, augmentedOriginalIso_naturality, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The target row includes naturally into the augmented total. -/
@[reassoc]
theorem targetInclusion_naturality (u : P ⟶ Q) (v : A ⟶ B)
    (w : u.f 0 ≫ δ = ε ≫ v) (n : ℤ) :
    v.f n ≫ targetInclusion Q B δ hδ n =
      targetInclusion P A ε hε n ≫
        (augmentedTotalMap (hε := hε) (hδ := hδ) u v w).f n := by
  simp only [targetInclusion, Category.assoc, augmentedTotalMap_ι,
    augmentedZeroIso_inv_naturality_assoc]

/-- The preceding unaugmented total includes naturally into the augmented total. -/
@[reassoc]
theorem originalInclusion_naturality (u : P ⟶ Q) (v : A ⟶ B)
    (w : u.f 0 ≫ δ = ε ≫ v) (n : ℤ) :
    (originalTotalMap u).f (n - 1) ≫ originalInclusion Q B δ hδ n =
      originalInclusion P A ε hε n ≫
        (augmentedTotalMap (hε := hε) (hδ := hδ) u v w).f n := by
  apply HomologicalComplex₂.total.hom_ext (K := originalBicomplex P)
    (c₁₂ := ComplexShape.down ℤ)
  intro p q hpq
  cases q with
  | negSucc m =>
      exact (originalPoint_negative P p (Int.negSucc m) (by omega)).eq_of_src _ _
  | ofNat m =>
      simp only [Category.assoc, originalTotalMap_ι_assoc, originalInclusion_ι,
        originalInclusion_ι_assoc, augmentedTotalMap_ι,
        augmentedOriginalIso_inv_naturality_assoc]

/-- The first cofiber coordinate maps by the preceding unaugmented total map. -/
@[reassoc]
theorem inl_cofiberMap (u : P ⟶ Q) (v : A ⟶ B)
    (w : u.f 0 ≫ δ = ε ≫ v) (n : ℤ) :
    HomologicalComplex.homotopyCofiber.inlX (totalAugmentation P A ε hε)
        (n - 1) n (by change (n - 1) + 1 = n; omega) ≫
      (cofiberMap (hε := hε) (hδ := hδ) u v w).f n =
        (originalTotalMap u).f (n - 1) ≫
          HomologicalComplex.homotopyCofiber.inlX (totalAugmentation Q B δ hδ)
            (n - 1) n (by change (n - 1) + 1 = n; omega) := by
  simp [cofiberMap, augmentationArrowMap,
    HomologicalComplex.homotopyCofiber.mapArrowHom,
    HomologicalComplex.homotopyCofiber.desc_f _ _ _ _ _
      (show (ComplexShape.down ℤ).Rel n (n - 1) by change (n - 1) + 1 = n; omega),
    HomologicalComplex.homotopyCofiber.inrCompHomotopy_hom _ _ _ _
      (show (ComplexShape.down ℤ).Rel n (n - 1) by change (n - 1) + 1 = n; omega)]

/-- The second cofiber coordinate maps by the target map. -/
@[reassoc]
theorem inr_cofiberMap (u : P ⟶ Q) (v : A ⟶ B)
    (w : u.f 0 ≫ δ = ε ≫ v) (n : ℤ) :
    HomologicalComplex.homotopyCofiber.inrX (totalAugmentation P A ε hε) n ≫
        (cofiberMap (hε := hε) (hδ := hδ) u v w).f n =
      v.f n ≫ HomologicalComplex.homotopyCofiber.inrX (totalAugmentation Q B δ hδ) n := by
  simp [cofiberMap, augmentationArrowMap,
    HomologicalComplex.homotopyCofiber.mapArrowHom]

/-- Compatible squares commute with the inverse signed degree chart. -/
@[reassoc]
theorem cofiberMap_fromCofiber (u : P ⟶ Q) (v : A ⟶ B)
    (w : u.f 0 ≫ δ = ε ≫ v) (n : ℤ) :
    (cofiberMap (hε := hε) (hδ := hδ) u v w).f n ≫ fromCofiber Q B δ hδ n =
      fromCofiber P A ε hε n ≫
        (augmentedTotalMap (hε := hε) (hδ := hδ) u v w).f n := by
  apply HomologicalComplex.homotopyCofiber.ext_from_X
    (totalAugmentation P A ε hε) (n - 1) n
    (by change (n - 1) + 1 = n; omega)
  · simp only [Category.assoc, inl_cofiberMap_assoc, fromCofiber_inl,
      fromCofiber_inl_assoc, CategoryTheory.Linear.comp_units_smul,
      CategoryTheory.Linear.units_smul_comp, originalInclusion_naturality]
  · simp only [Category.assoc, inr_cofiberMap_assoc, fromCofiber_inr,
      fromCofiber_inr_assoc, targetInclusion_naturality]

/-- Compatible squares commute with the forward signed degree chart. -/
@[reassoc]
theorem augmentedTotalMap_toCofiber (u : P ⟶ Q) (v : A ⟶ B)
    (w : u.f 0 ≫ δ = ε ≫ v) (n : ℤ) :
    (augmentedTotalMap (hε := hε) (hδ := hδ) u v w).f n ≫ toCofiber Q B δ hδ n =
      toCofiber P A ε hε n ≫ (cofiberMap (hε := hε) (hδ := hδ) u v w).f n := by
  apply (cancel_mono (degreeIso Q B δ hδ n).inv).1
  simp only [degreeIso_inv, Category.assoc, toCofiber_fromCofiber, Category.comp_id,
    cofiberMap_fromCofiber, toCofiber_fromCofiber_assoc, Category.id_comp]

/-- The constructed degree isomorphisms are natural under compatible augmentation squares. -/
theorem degreeIso_naturality (u : P ⟶ Q) (v : A ⟶ B)
    (w : u.f 0 ≫ δ = ε ≫ v) (n : ℤ) :
    (augmentedTotalMap (hε := hε) (hδ := hδ) u v w).f n ≫
        (degreeIso Q B δ hδ n).hom =
      (degreeIso P A ε hε n).hom ≫ (cofiberMap (hε := hε) (hδ := hδ) u v w).f n :=
  augmentedTotalMap_toCofiber u v w n

end HomologicalComplex₂.NatRowAugmentation
