/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.HomProductLeftE1.RowHomology

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex HomologicalComplex₂

universe v u

namespace CategoryTheory.ProjectiveResolution

local notation "cN" => ComplexShape.down ℕ
local notation "cZ" => ComplexShape.down ℤ

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Take the cochain opposite of a resolution-row map and apply the original
coefficient-degree sign to both differentials. -/
def signedUnopRowMap {K L : ChainComplex (AddCommGrpCat.{v}ᵒᵖ) ℕ} (f : K ⟶ L) (q : ℤ) :
    L.unop.integerUnitScaled q.negOnePow ⟶ K.unop.integerUnitScaled q.negOnePow :=
  integerUnitScaledNatCochainMap q.negOnePow
    ((HomologicalComplex.unopFunctor AddCommGrpCat.{v} cN).map f.op)

theorem signedUnopRowMap_comp {K L M : ChainComplex (AddCommGrpCat.{v}ᵒᵖ) ℕ}
    (f : K ⟶ L) (g : L ⟶ M) (q : ℤ) :
    signedUnopRowMap (f ≫ g) q = signedUnopRowMap g q ≫ signedUnopRowMap f q := by
  apply HomologicalComplex.hom_ext
  intro n
  rfl

/-- The actual signed cochain E1 row map of the two-axis product comparison. -/
def productCoefficientE1Map {L M : HomologicalComplex₂ (AddCommGrpCat.{v}ᵒᵖ) cZ cN}
    (f : L ⟶ M) (q : ℤ) :
    (resolutionHomologyRow M q).unop.integerUnitScaled q.negOnePow ⟶
      (resolutionHomologyRow L q).unop.integerUnitScaled q.negOnePow :=
  signedUnopRowMap (resolutionHomologyRowMap f q) q

theorem productCoefficientE1Map_comm {L M : HomologicalComplex₂ (AddCommGrpCat.{v}ᵒᵖ) cZ cN}
    (f : L ⟶ M) (q : ℤ) {J K : ChainComplex (AddCommGrpCat.{v}ᵒᵖ) ℕ}
    (e : L.homology q ≅ J) (e' : M.homology q ≅ K) (g : J ⟶ K)
    (h : homologyMap f q ≫ e'.hom = e.hom ≫ g) :
    signedUnopRowMap ((resolutionHomologyRowIso M q).inv ≫ e'.hom) q ≫
        productCoefficientE1Map f q =
      signedUnopRowMap g q ≫ signedUnopRowMap ((resolutionHomologyRowIso L q).inv ≫ e.hom) q := by
  let r := resolutionHomologyRowIso L q
  let r' := resolutionHomologyRowIso M q
  let φ := resolutionHomologyRowMap f q
  have hn : homologyMap f q ≫ r'.hom = r.hom ≫ φ :=
    resolutionHomologyRowIso_naturality f q
  have hc : φ ≫ (r'.inv ≫ e'.hom) = (r.inv ≫ e.hom) ≫ g := by
    apply (cancel_epi r.hom).mp
    calc
      r.hom ≫ (φ ≫ (r'.inv ≫ e'.hom)) =
          (homologyMap f q ≫ r'.hom) ≫ (r'.inv ≫ e'.hom) := by
        rw [← Category.assoc r.hom, ← hn]
      _ = homologyMap f q ≫ e'.hom := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = e.hom ≫ g := h
      _ = r.hom ≫ ((r.inv ≫ e.hom) ≫ g) := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
  simpa only [productCoefficientE1Map, signedUnopRowMap_comp] using
    congrArg (fun w : resolutionHomologyRow L q ⟶ K => signedUnopRowMap w q) hc

/-- A quasi-isomorphism of the actual augmentation on homology rows gives a
quasi-isomorphism of the actual E1 map with the coefficient-degree sign. -/
theorem productCoefficientE1Map_quasiIso {L M : HomologicalComplex₂ (AddCommGrpCat.{v}ᵒᵖ) cZ cN}
    (f : L ⟶ M) (q : ℤ) [QuasiIso (homologyMap f q)] :
    QuasiIso (productCoefficientE1Map f q) := by
  let e := resolutionHomologyRowIso L q
  let e' := resolutionHomologyRowIso M q
  let g := resolutionHomologyRowMap f q
  letI : QuasiIso (e.hom ≫ g) := by
    rw [← resolutionHomologyRowIso_naturality f q]
    infer_instance
  have hg : QuasiIso g := quasiIso_of_comp_left e.hom g
  let gUnop := (HomologicalComplex.unopFunctor AddCommGrpCat.{v} cN).map g.op
  have hgUnop : QuasiIso gUnop :=
    (HomologicalComplex.quasiIso_unopFunctor_map_iff g).2 hg
  unfold productCoefficientE1Map signedUnopRowMap
  exact @HomologicalComplex.integerUnitScaledNatCochainMap_quasiIso
    AddCommGrpCat.{v} _ _ _ _ q.negOnePow gUnop hgUnop

end CategoryTheory.ProjectiveResolution
