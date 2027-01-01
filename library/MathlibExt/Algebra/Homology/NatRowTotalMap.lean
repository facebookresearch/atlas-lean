/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NatRowTotalCofan
public import Mathlib.Tactic

/-! Actual total maps and diagonal injection naturality for extended Nat rows. -/

@[expose] public section

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex₂

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

noncomputable def natRowBicomplexFunctor :
    ChainComplex (ChainComplex C ℤ) ℕ ⥤
      HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ) :=
  (ComplexShape.embeddingDownNatToInt.extendFunctor (ChainComplex C ℤ)) ⋙
    HomologicalComplex₂.flipFunctor C (ComplexShape.down ℤ) (ComplexShape.down ℤ)

noncomputable def natRowBicomplexMap {Q R : ChainComplex (ChainComplex C ℤ) ℕ}
    (φ : Q ⟶ R) : natRowBicomplex Q ⟶ natRowBicomplex R :=
  (natRowBicomplexFunctor (C := C)).map φ

lemma natRowTermIso_inv_map {Q R : ChainComplex (ChainComplex C ℤ) ℕ}
    (φ : Q ⟶ R) (p : ℤ) (m : ℕ) :
    (natRowTermIso Q p m).inv ≫ ((natRowBicomplexMap φ).f p).f (m : ℤ) =
      (φ.f m).f p ≫ (natRowTermIso R p m).inv := by
  have hm : ComplexShape.embeddingDownNatToInt.f m = (m : ℤ) := rfl
  change (Q.extendXIso ComplexShape.embeddingDownNatToInt hm).inv.f p ≫
    ((HomologicalComplex.extendMap φ ComplexShape.embeddingDownNatToInt).f (m : ℤ)).f p =
      (φ.f m).f p ≫ (R.extendXIso ComplexShape.embeddingDownNatToInt hm).inv.f p
  have hmap := HomologicalComplex.extendMap_f φ ComplexShape.embeddingDownNatToInt hm
  rw [HomologicalComplex.congr_hom hmap p]
  change (natRowTermIso Q p m).inv ≫
      ((natRowTermIso Q p m).hom ≫ (φ.f m).f p ≫ (natRowTermIso R p m).inv) =
    (φ.f m).f p ≫ (natRowTermIso R p m).inv
  rw [← Category.assoc, (natRowTermIso Q p m).inv_hom_id, Category.id_comp]

noncomputable def natRowTotalMap {Q R : ChainComplex (ChainComplex C ℤ) ℕ}
    [(natRowBicomplex Q).HasTotal (ComplexShape.down ℤ)]
    [(natRowBicomplex R).HasTotal (ComplexShape.down ℤ)] (φ : Q ⟶ R) :
    (natRowBicomplex Q).total (ComplexShape.down ℤ) ⟶
      (natRowBicomplex R).total (ComplexShape.down ℤ) :=
  HomologicalComplex₂.total.map (natRowBicomplexMap φ) (ComplexShape.down ℤ)

@[simp] lemma natRowTotalMap_comp {Q R T : ChainComplex (ChainComplex C ℤ) ℕ}
    [(natRowBicomplex Q).HasTotal (ComplexShape.down ℤ)]
    [(natRowBicomplex R).HasTotal (ComplexShape.down ℤ)]
    [(natRowBicomplex T).HasTotal (ComplexShape.down ℤ)] (φ : Q ⟶ R) (ψ : R ⟶ T) :
    natRowTotalMap (φ ≫ ψ) = natRowTotalMap φ ≫ natRowTotalMap ψ := by
  have hmap : natRowBicomplexMap (φ ≫ ψ) =
      natRowBicomplexMap φ ≫ natRowBicomplexMap ψ :=
    (natRowBicomplexFunctor (C := C)).map_comp φ ψ
  change HomologicalComplex₂.total.map (natRowBicomplexMap (φ ≫ ψ)) (ComplexShape.down ℤ) =
    HomologicalComplex₂.total.map (natRowBicomplexMap φ) (ComplexShape.down ℤ) ≫
      HomologicalComplex₂.total.map (natRowBicomplexMap ψ) (ComplexShape.down ℤ)
  rw [hmap]
  exact HomologicalComplex₂.total.map_comp
    (natRowBicomplexMap φ) (natRowBicomplexMap ψ) (ComplexShape.down ℤ)

@[reassoc] lemma natRowTotalι_map {Q R : ChainComplex (ChainComplex C ℤ) ℕ}
    [(natRowBicomplex Q).HasTotal (ComplexShape.down ℤ)]
    [(natRowBicomplex R).HasTotal (ComplexShape.down ℤ)]
    (φ : Q ⟶ R) (n : ℤ) (m : ℕ) :
    natRowTotalι Q n m ≫ (natRowTotalMap φ).f n =
      (φ.f m).f (n - (m : ℤ)) ≫ natRowTotalι R n m := by
  calc
    natRowTotalι Q n m ≫ (natRowTotalMap φ).f n =
        (natRowTermIso Q (n - (m : ℤ)) m).inv ≫
          ((natRowBicomplexMap φ).f (n - (m : ℤ))).f (m : ℤ) ≫
            (natRowBicomplex R).ιTotal (ComplexShape.down ℤ)
              (n - (m : ℤ)) (m : ℤ) n (by change n - (m : ℤ) + (m : ℤ) = n; omega) := by
      rw [natRowTotalι, natRowTotalMap, Category.assoc, HomologicalComplex₂.ιTotal_map]
    _ = (φ.f m).f (n - (m : ℤ)) ≫ natRowTotalι R n m := by
      rw [← Category.assoc, natRowTermIso_inv_map, Category.assoc]
      rfl

end HomologicalComplex₂
