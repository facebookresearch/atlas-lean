/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Homology.ChainComplex.DegreewiseSplit
public import MathlibExt.Algebra.Homology.PartialTotalSuccessor
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy

/-!
# Contractions of rows in partial totals

A contraction in chosen coordinates of a signed bicomplex row induces a contraction
of that row in total degree. Transporting the extended homotopy back into the chosen
coordinates recovers its original components. If the new row in a successor
partial-total step is contractible, the inclusion of the previous stage is a
chain homotopy equivalence.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe v u

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  (B : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))

/-- Transport a contraction through an isomorphism from the signed row and extend it
by zero along the translation from row degree to total degree. -/
def totalRowContractionOfIso (p : ℕ) {D : ChainComplex C ℕ}
    (e : B.signedRow p ≅ D) (h : Homotopy (𝟙 D) 0) :
    Homotopy (𝟙 (B.totalRow p)) 0 := by
  let R : HomologicalComplex C (ComplexShape.down' (1 : ℕ)) := B.signedRow p
  let emb := ComplexShape.embeddingDown'Add (1 : ℕ) p
  let hEmb : emb.IsRelIff :=
    inferInstanceAs (ComplexShape.embeddingDown'Add (1 : ℕ) p).IsRelIff
  have hId : (e.hom ≫ 𝟙 D) ≫ e.inv = 𝟙 R := by
    change (e.hom ≫ 𝟙 D) ≫ e.inv = 𝟙 (B.signedRow p)
    rw [Category.comp_id, e.hom_inv_id]
  have hZero : (e.hom ≫ (0 : D ⟶ D)) ≫ e.inv = 0 := by
    rw [comp_zero, zero_comp]
  let hR : Homotopy (𝟙 R) 0 :=
    (Homotopy.ofEq hId.symm).trans
      (((h.compLeft e.hom).compRight e.inv).trans (Homotopy.ofEq hZero))
  change Homotopy (𝟙 (R.extend emb)) 0
  have hI : 𝟙 (R.extend emb) = HomologicalComplex.extendMap (𝟙 R) emb :=
    (HomologicalComplex.extendMap_id (e := emb) (K := R)).symm
  have hZ : HomologicalComplex.extendMap (0 : R ⟶ R) emb = 0 :=
    HomologicalComplex.extendMap_zero (e := emb) (K := R) (L := R)
  let extended := @Homotopy.extend ℕ ℕ (ComplexShape.down' (1 : ℕ))
    (ComplexShape.down' (1 : ℕ)) C _ _ _ R R (𝟙 R) 0 hR emb hEmb
  exact (Homotopy.ofEq hI).trans (extended.trans (Homotopy.ofEq hZ))

/-- In chosen signed-row coordinates, the extended contraction at total degrees
q + p and q' + p recovers the original component at row degrees q and q'. -/
theorem totalRowContractionOfIso_hom_signedRow (p : ℕ) {D : ChainComplex C ℕ}
    (e : B.signedRow p ≅ D) (h : Homotopy (𝟙 D) 0) (q q' : ℕ) :
    e.inv.f q ≫ (B.totalRowXIso p q (q + p) (Nat.add_comm p q)).inv ≫
      (B.totalRowContractionOfIso p e h).hom (q + p) (q' + p) ≫
      (B.totalRowXIso p q' (q' + p) (Nat.add_comm p q')).hom ≫ e.hom.f q' =
    h.hom q q' := by
  let R : HomologicalComplex C (ComplexShape.down' (1 : ℕ)) := B.signedRow p
  let emb := ComplexShape.embeddingDown'Add (1 : ℕ) p
  let hEmb : emb.IsRelIff :=
    inferInstanceAs (ComplexShape.embeddingDown'Add (1 : ℕ) p).IsRelIff
  have hId : (e.hom ≫ 𝟙 D) ≫ e.inv = 𝟙 R := by
    change (e.hom ≫ 𝟙 D) ≫ e.inv = 𝟙 (B.signedRow p)
    rw [Category.comp_id, e.hom_inv_id]
  have hZero : (e.hom ≫ (0 : D ⟶ D)) ≫ e.inv = 0 := by
    rw [comp_zero, zero_comp]
  let hR : Homotopy (𝟙 R) 0 :=
    (Homotopy.ofEq hId.symm).trans
      (((h.compLeft e.hom).compRight e.inv).trans (Homotopy.ofEq hZero))
  let extended := @Homotopy.extend ℕ ℕ (ComplexShape.down' (1 : ℕ))
    (ComplexShape.down' (1 : ℕ)) C _ _ _ R R (𝟙 R) 0 hR emb hEmb
  let X : (B.totalRow p).X (q + p) ≅ R.X q :=
    B.totalRowXIso p q (q + p) (Nat.add_comm p q)
  let Y : (B.totalRow p).X (q' + p) ≅ R.X q' :=
    B.totalRowXIso p q' (q' + p) (Nat.add_comm p q')
  let fromSource : D.X q ⟶ (B.totalRow p).X (q + p) := e.inv.f q ≫ X.inv
  let toTarget : (B.totalRow p).X (q' + p) ⟶ D.X q' := Y.hom ≫ e.hom.f q'
  let toSource : (B.totalRow p).X (q + p) ⟶ D.X q := X.hom ≫ e.hom.f q
  let fromTarget : D.X q' ⟶ (B.totalRow p).X (q' + p) := e.inv.f q' ≫ Y.inv
  have hTransport : hR.hom q q' = e.hom.f q ≫ h.hom q q' ≫ e.inv.f q' := by
    change 0 + (((e.hom.f q ≫ h.hom q q') ≫ e.inv.f q') + 0) = _
    rw [zero_add, add_zero, Category.assoc]
  let component : (B.totalRow p).X (q + p) ⟶ (B.totalRow p).X (q' + p) :=
    (B.totalRowContractionOfIso p e h).hom (q + p) (q' + p)
  let extendedComponent : (B.totalRow p).X (q + p) ⟶ (B.totalRow p).X (q' + p) :=
    extended.hom (q + p) (q' + p)
  have hExtended : component = extendedComponent := by
    change 0 + (extendedComponent + 0) = extendedComponent
    rw [zero_add, add_zero]
  have hCoordinates : extendedComponent = X.hom ≫ hR.hom q q' ≫ Y.inv :=
    @Homotopy.extend_hom_eq ℕ ℕ (ComplexShape.down' (1 : ℕ))
      (ComplexShape.down' (1 : ℕ)) C _ _ _ R R (𝟙 R) 0
      hR emb hEmb (q + p) (q' + p) q q' rfl rfl
  have hConjugation : X.hom ≫ hR.hom q q' ≫ Y.inv =
      X.hom ≫ (e.hom.f q ≫ h.hom q q' ≫ e.inv.f q') ≫ Y.inv :=
    congrArg (fun f : R.X q ⟶ R.X q' => X.hom ≫ f ≫ Y.inv) hTransport
  have hReassociate : X.hom ≫ (e.hom.f q ≫ h.hom q q' ≫ e.inv.f q') ≫ Y.inv =
      toSource ≫ h.hom q q' ≫ fromTarget := by
    change X.hom ≫ (e.hom.f q ≫ h.hom q q' ≫ e.inv.f q') ≫ Y.inv =
      (X.hom ≫ e.hom.f q) ≫ h.hom q q' ≫ (e.inv.f q' ≫ Y.inv)
    simp only [Category.assoc]
  have hComponent : component = toSource ≫ h.hom q q' ≫ fromTarget :=
    Eq.trans hExtended (Eq.trans hCoordinates (Eq.trans hConjugation hReassociate))
  have hEnter : fromSource ≫ toSource = 𝟙 (D.X q) := by
    change (e.inv.f q ≫ X.inv) ≫ X.hom ≫ e.hom.f q = _
    rw [Category.assoc, Iso.inv_hom_id_assoc X]
    exact HomologicalComplex.congr_hom e.inv_hom_id q
  have hExit : fromTarget ≫ toTarget = 𝟙 (D.X q') := by
    change (e.inv.f q' ≫ Y.inv) ≫ Y.hom ≫ e.hom.f q' = _
    rw [Category.assoc, Iso.inv_hom_id_assoc Y]
    exact HomologicalComplex.congr_hom e.inv_hom_id q'
  have hGroupSource : e.inv.f q ≫ X.inv ≫ component ≫ toTarget =
      fromSource ≫ component ≫ toTarget :=
    (Category.assoc (e.inv.f q) X.inv (component ≫ toTarget)).symm
  have hSubstitute : fromSource ≫ component ≫ toTarget =
      fromSource ≫ (toSource ≫ h.hom q q' ≫ fromTarget) ≫ toTarget :=
    congrArg (fun f : (B.totalRow p).X (q + p) ⟶ (B.totalRow p).X (q' + p) =>
      fromSource ≫ f ≫ toTarget) hComponent
  have hGroupEndpoints : fromSource ≫ (toSource ≫ h.hom q q' ≫ fromTarget) ≫ toTarget =
      (fromSource ≫ toSource) ≫ h.hom q q' ≫ (fromTarget ≫ toTarget) := by
    simp only [Category.assoc]
  have hCancel : (fromSource ≫ toSource) ≫ h.hom q q' ≫ (fromTarget ≫ toTarget) =
      h.hom q q' := by
    rw [hEnter, hExit, Category.id_comp, Category.comp_id]
  change e.inv.f q ≫ X.inv ≫ component ≫ toTarget = h.hom q q'
  exact Eq.trans hGroupSource (Eq.trans hSubstitute (Eq.trans hGroupEndpoints hCancel))

section Successor

variable [HasFiniteCoproducts C]

local instance : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteCoproducts
local instance : HasBinaryBiproducts C := hasBinaryBiproducts_of_finite_biproducts C

/-- A contraction of the new signed extended row gives a homotopy equivalence between
consecutive partial totals, using the degreewise splitting of the successor sequence. -/
def partialTotalSuccHomotopyEquivOfRowContraction (m : ℕ)
    (h : Homotopy (𝟙 (B.totalRow (m + 1))) 0) :
    HomotopyEquiv (B.partialTotal m) (B.partialTotal (m + 1)) :=
  ChainComplex.homotopyEquivOfDegreewiseSplit
    (B.partialTotalSuccShortComplex m) (fun n => B.partialTotalSuccDegreeSplitting m n) h

/-- The forward map of the homotopy equivalence is the inclusion of the previous
partial-total stage. -/
theorem partialTotalSuccHomotopyEquivOfRowContraction_hom (m : ℕ)
    (h : Homotopy (𝟙 (B.totalRow (m + 1))) 0) :
    (B.partialTotalSuccHomotopyEquivOfRowContraction m h).hom =
      B.partialTotalMap (Nat.le_succ m) :=
  ChainComplex.homotopyEquivOfDegreewiseSplit_hom
    (B.partialTotalSuccShortComplex m) (fun n => B.partialTotalSuccDegreeSplitting m n) h

end Successor

end HomologicalComplex₂
