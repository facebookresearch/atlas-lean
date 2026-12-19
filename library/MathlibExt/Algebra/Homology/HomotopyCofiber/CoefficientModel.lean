/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.CoefficientNaturality

/-!
# Coefficient naturality of the mapped-cofiber model

The additive-functor cofiber isomorphism compares the image of the
original cofiber with the cofiber of the actual mapped arrow. It is
natural under arbitrary coefficient transformations. Taking homology
therefore gives a commuting square with the middle component of the
canonical coefficient kernel-cokernel row map. No preservation of the
original homology object is asserted.
-/

@[expose] public noncomputable section

open CategoryTheory Limits

namespace HomologicalComplex

universe u₁ u₂ v₁ v₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]
variable (F G : C ⥤ D) [F.Additive] [G.Additive]
variable {X Y : ChainComplex C ℤ} (φ : X ⟶ Y)

private lemma coefficientModel_map_inl (H : C ⥤ D) [H.Additive]
    (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel j i) :
    H.map (homotopyCofiber.inlX φ i j hij) ≫
        (homotopyCofiber.mapHomologicalComplexObjXIso φ H j).hom =
      homotopyCofiber.inlX ((H.mapHomologicalComplex (ComplexShape.down ℤ)).map φ)
        i j hij := by
  rw [← homotopyCofiber.inlX_mapHomologicalComplexObjXIso_inv_assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The actual mapped-cofiber isomorphism is natural under coefficient transformations. -/
lemma cofiberCoefficientModel_naturality (θ : F ⟶ G) :
    (NatTrans.mapHomologicalComplex θ (ComplexShape.down ℤ)).app (homotopyCofiber φ) ≫
        (homotopyCofiber.mapHomologicalComplexObjIso φ G).hom =
      (homotopyCofiber.mapHomologicalComplexObjIso φ F).hom ≫
        (cofiberSequenceMap ((F.mapHomologicalComplex (ComplexShape.down ℤ)).map φ)
          ((G.mapHomologicalComplex (ComplexShape.down ℤ)).map φ)
          (((CategoryTheory.Functor.mapArrowFunctor
            (ChainComplex C ℤ) (ChainComplex D ℤ)).map
              (NatTrans.mapHomologicalComplex θ (ComplexShape.down ℤ))).app
                (Arrow.mk φ))).τ₂ := by
  let a := ((CategoryTheory.Functor.mapArrowFunctor
    (ChainComplex C ℤ) (ChainComplex D ℤ)).map
      (NatTrans.mapHomologicalComplex θ (ComplexShape.down ℤ))).app (Arrow.mk φ)
  let φF := (F.mapHomologicalComplex (ComplexShape.down ℤ)).map φ
  let φG := (G.mapHomologicalComplex (ComplexShape.down ℤ)).map φ
  apply HomologicalComplex.hom_ext
  intro n
  change θ.app ((homotopyCofiber φ).X n) ≫
      (homotopyCofiber.mapHomologicalComplexObjXIso φ G n).hom =
    (homotopyCofiber.mapHomologicalComplexObjXIso φ F n).hom ≫
      (cofiberSequenceMap φF φG a).τ₂.f n
  apply (cancel_epi (homotopyCofiber.mapHomologicalComplexObjXIso φ F n).inv).1
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  apply homotopyCofiber.ext_from_X φF n (n - 1)
    (by simp only [ComplexShape.down_Rel]; omega)
  · have h : homotopyCofiber.inlX φF (n - 1) n
        (by simp only [ComplexShape.down_Rel]; omega) ≫
          (cofiberSequenceMap φF φG a).τ₂.f n =
        θ.app (X.X (n - 1)) ≫ homotopyCofiber.inlX φG (n - 1) n
          (by simp only [ComplexShape.down_Rel]; omega) := by
      simpa only [cofiberSequenceMap_τ₂, homotopyCofiber.mapArrowHom,
        homotopyCofiber.inlX_desc_f, Homotopy.trans_hom, Homotopy.ofEq_hom,
        Homotopy.compLeft_hom, homotopyCofiber.inrCompHomotopy_hom,
        zero_add, add_zero]
    rw [h]
    rw [homotopyCofiber.inlX_mapHomologicalComplexObjXIso_inv_assoc]
    calc
      F.map (homotopyCofiber.inlX φ (n - 1) n
          (by simp only [ComplexShape.down_Rel]; omega)) ≫
          θ.app ((homotopyCofiber φ).X n) ≫
          (homotopyCofiber.mapHomologicalComplexObjXIso φ G n).hom =
        (θ.app (X.X (n - 1)) ≫
          G.map (homotopyCofiber.inlX φ (n - 1) n
            (by simp only [ComplexShape.down_Rel]; omega))) ≫
          (homotopyCofiber.mapHomologicalComplexObjXIso φ G n).hom := by
            rw [← Category.assoc, θ.naturality]
      _ = θ.app (X.X (n - 1)) ≫ homotopyCofiber.inlX φG (n - 1) n
          (by simp only [ComplexShape.down_Rel]; omega) := by
        rw [Category.assoc, coefficientModel_map_inl]
  · have h : homotopyCofiber.inrX φF n ≫ (cofiberSequenceMap φF φG a).τ₂.f n =
        θ.app (Y.X n) ≫ homotopyCofiber.inrX φG n := by
      have h := congrArg (fun f => f.f n) (cofiberSequenceMap φF φG a).comm₁₂
      simpa only [cofiberSequence, HomologicalComplex.comp_f,
        cofiberSequenceMap_τ₁] using h.symm
    rw [h]
    rw [homotopyCofiber.inrX_mapHomologicalComplexObjXIso_inv_assoc]
    calc
      F.map (homotopyCofiber.inrX φ n) ≫ θ.app ((homotopyCofiber φ).X n) ≫
          (homotopyCofiber.mapHomologicalComplexObjXIso φ G n).hom =
        (θ.app (Y.X n) ≫ G.map (homotopyCofiber.inrX φ n)) ≫
          (homotopyCofiber.mapHomologicalComplexObjXIso φ G n).hom := by
            rw [← Category.assoc, θ.naturality]
      _ = θ.app (Y.X n) ≫ homotopyCofiber.inrX φG n := by
        rw [Category.assoc, homotopyCofiber.map_inrX_mapHomologicalComplexObjXIso_hom]

/-- The coefficient model gives an actual isomorphism on the mapped cofiber's homology. -/
def cofiberCoefficientModelHomologyIso (n : ℤ) :
    ((F.mapHomologicalComplex (ComplexShape.down ℤ)).obj (homotopyCofiber φ)).homology n ≅
      (homotopyCofiber ((F.mapHomologicalComplex (ComplexShape.down ℤ)).map φ)).homology n :=
  (homologyFunctor D (ComplexShape.down ℤ) n).mapIso
    (homotopyCofiber.mapHomologicalComplexObjIso φ F)

/-- The homology model commutes with the actual coefficient row's middle map. -/
lemma cofiberCoefficientModelHomologyIso_naturality (θ : F ⟶ G) (n : ℤ) :
    homologyMap ((NatTrans.mapHomologicalComplex θ (ComplexShape.down ℤ)).app
      (homotopyCofiber φ)) n ≫ (cofiberCoefficientModelHomologyIso G φ n).hom =
    (cofiberCoefficientModelHomologyIso F φ n).hom ≫
      ((cofiberCoefficientRowNatTrans F G θ n).app (Arrow.mk φ)).τ₂ := by
  simpa only [homologyMap_comp] using
    congrArg (fun f => homologyMap f n) (cofiberCoefficientModel_naturality F G φ θ)

end HomologicalComplex
