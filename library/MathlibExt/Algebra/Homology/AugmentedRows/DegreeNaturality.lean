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
  HomologicalComplex₂.ιTotal_map (K := augmentedBicomplex P A ε hε)
    (L := augmentedBicomplex Q B δ hδ)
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
      have originalDegree : p + (m : ℤ) = n - 1 := hpq
      have augmentedDegree : p + ((m + 1 : ℕ) : ℤ) = n := by omega
      let shape := ComplexShape.down ℤ
      let originalιP := (originalBicomplex P).ιTotal shape p (m : ℤ) (n - 1) originalDegree
      let originalιQ := (originalBicomplex Q).ιTotal shape p (m : ℤ) (n - 1) originalDegree
      let augmentedιP := (augmentedBicomplex P A ε hε).ιTotal shape p
        ((m + 1 : ℕ) : ℤ) n augmentedDegree
      let augmentedιQ := (augmentedBicomplex Q B δ hδ).ιTotal shape p
        ((m + 1 : ℕ) : ℤ) n augmentedDegree
      let sourceIso := augmentedOriginalIso P A ε hε p m
      let targetIso := augmentedOriginalIso Q B δ hδ p m
      let originalMap := (originalTotalMap u).f (n - 1)
      let augmentedMap := (augmentedTotalMap (hε := hε) (hδ := hδ) u v w).f n
      let originalComponent := ((originalBicomplexMap u).f p).f (m : ℤ)
      let augmentedComponent :=
        ((augmentedBicomplexMap (hε := hε) (hδ := hδ) u v w).f p).f ((m + 1 : ℕ) : ℤ)
      have originalMap_ι : originalιP ≫ originalMap = originalComponent ≫ originalιQ :=
        originalTotalMap_ι u p (m : ℤ) (n - 1) originalDegree
      have augmentedMap_ι : augmentedιP ≫ augmentedMap = augmentedComponent ≫ augmentedιQ :=
        augmentedTotalMap_ι (hε := hε) (hδ := hδ) u v w p
          ((m + 1 : ℕ) : ℤ) n augmentedDegree
      have sourceInclusion :
          originalιP ≫ originalInclusion P A ε hε n = sourceIso.inv ≫ augmentedιP :=
        originalInclusion_ι P A ε hε p m n originalDegree
      have targetInclusion :
          originalιQ ≫ originalInclusion Q B δ hδ n = targetIso.inv ≫ augmentedιQ :=
        originalInclusion_ι Q B δ hδ p m n originalDegree
      have pointSquare :
          sourceIso.inv ≫ augmentedComponent = originalComponent ≫ targetIso.inv :=
        augmentedOriginalIso_inv_naturality (hε := hε) (hδ := hδ) u v w p m
      change originalιP ≫ (originalMap ≫ originalInclusion Q B δ hδ n) =
        originalιP ≫ (originalInclusion P A ε hε n ≫ augmentedMap)
      calc
        _ = (originalιP ≫ originalMap) ≫ originalInclusion Q B δ hδ n :=
          (Category.assoc originalιP originalMap (originalInclusion Q B δ hδ n)).symm
        _ = (originalComponent ≫ originalιQ) ≫ originalInclusion Q B δ hδ n :=
          congrArg (fun f => f ≫ originalInclusion Q B δ hδ n) originalMap_ι
        _ = originalComponent ≫ (targetIso.inv ≫ augmentedιQ) :=
          (Category.assoc originalComponent originalιQ (originalInclusion Q B δ hδ n)).trans
            (congrArg (fun f => originalComponent ≫ f) targetInclusion)
        _ = (sourceIso.inv ≫ augmentedComponent) ≫ augmentedιQ :=
          (Category.assoc originalComponent targetIso.inv augmentedιQ).symm.trans
            (congrArg (fun f => f ≫ augmentedιQ) pointSquare.symm)
        _ = sourceIso.inv ≫ (augmentedιP ≫ augmentedMap) :=
          (Category.assoc sourceIso.inv augmentedComponent augmentedιQ).trans
            (congrArg (fun f => sourceIso.inv ≫ f) augmentedMap_ι.symm)
        _ = (originalιP ≫ originalInclusion P A ε hε n) ≫ augmentedMap :=
          (Category.assoc sourceIso.inv augmentedιP augmentedMap).symm.trans
            (congrArg (fun f => f ≫ augmentedMap) sourceInclusion.symm)
        _ = _ := Category.assoc originalιP (originalInclusion P A ε hε n) augmentedMap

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
  let component : (originalTotal P).X (n - 1) ⟶
      HomologicalComplex.homotopyCofiber.X (totalAugmentation Q B δ hδ) n :=
    (originalTotalMap u).f (n - 1) ≫
      HomologicalComplex.homotopyCofiber.inlX (totalAugmentation Q B δ hδ)
        (n - 1) n (by change (n - 1) + 1 = n; omega)
  change 0 + (component + 0) = component
  simp only [zero_add, add_zero]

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
  · simp only [inl_cofiberMap_assoc, fromCofiber_inl, fromCofiber_inl_assoc,
      CategoryTheory.Linear.comp_units_smul, CategoryTheory.Linear.units_smul_comp]
    let sign := ((n - 1).negOnePow)⁻¹
    change sign • ((originalTotalMap u).f (n - 1) ≫ originalInclusion Q B δ hδ n) =
      sign • (originalInclusion P A ε hε n ≫
        (augmentedTotalMap (hε := hε) (hδ := hδ) u v w).f n)
    exact congrArg
      (fun f : (originalTotal P).X (n - 1) ⟶ (augmentedTotal Q B δ hδ).X n => sign • f)
      (originalInclusion_naturality (hε := hε) (hδ := hδ) u v w n)
  · simp only [inr_cofiberMap_assoc, fromCofiber_inr, fromCofiber_inr_assoc]
    exact targetInclusion_naturality (hε := hε) (hδ := hδ) u v w n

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
