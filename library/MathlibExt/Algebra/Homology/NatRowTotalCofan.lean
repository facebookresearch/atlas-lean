/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.Algebra.Homology.Embedding.Extend
public import MathlibExt.Algebra.Homology.Embedding.DownNatToInt
public import MathlibExt.Algebra.Homology.TensorSignsDownInt
public import Mathlib.Tactic

/-!
Actual diagonal coproducts of an extended Nat-row complex are indexed by its nonnegative rows.
-/

@[expose] public section

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex₂

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (Q : ChainComplex (ChainComplex C ℤ) ℕ)

noncomputable abbrev natRowBicomplex : HomologicalComplex₂ C
    (ComplexShape.down ℤ) (ComplexShape.down ℤ) :=
  HomologicalComplex₂.flip
    (Q.extend ComplexShape.embeddingDownNatToInt :
      HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ))

noncomputable def natRowTermIso (p : ℤ) (m : ℕ) :
    ((natRowBicomplex Q).X p).X (m : ℤ) ≅ (Q.X m).X p :=
  (HomologicalComplex.eval C (ComplexShape.down ℤ) p).mapIso
    (Q.extendXIso ComplexShape.embeddingDownNatToInt rfl)

lemma natRowTerm_isZero_neg (p q : ℤ) (hq : q < 0) :
    IsZero (((natRowBicomplex Q).X p).X q) := by
  have hD : IsZero ((Q.extend ComplexShape.embeddingDownNatToInt).X q) :=
    Q.isZero_extend_X ComplexShape.embeddingDownNatToInt q (by
      intro m
      change (m : ℤ) ≠ q
      omega)
  let R : ChainComplex C ℤ := (Q.extend ComplexShape.embeddingDownNatToInt).X q
  have hR : (𝟙 R : R ⟶ R) = 0 := hD.eq_of_src _ _
  apply (IsZero.iff_id_eq_zero (((natRowBicomplex Q).X p).X q)).mpr
  change HomologicalComplex.Hom.f (𝟙 R : R ⟶ R) p =
    HomologicalComplex.Hom.f (0 : R ⟶ R) p
  exact HomologicalComplex.congr_hom hR p

variable [(natRowBicomplex Q).HasTotal (ComplexShape.down ℤ)]

noncomputable def natRowTotalι (n : ℤ) (m : ℕ) :
    (Q.X m).X (n - (m : ℤ)) ⟶
      ((natRowBicomplex Q).total (ComplexShape.down ℤ)).X n :=
  (natRowTermIso Q (n - (m : ℤ)) m).inv ≫
    (natRowBicomplex Q).ιTotal (ComplexShape.down ℤ)
      (n - (m : ℤ)) (m : ℤ) n (by change n - (m : ℤ) + (m : ℤ) = n; omega)

noncomputable def natRowTotalCofan (n : ℤ) :
    Cofan (fun m : ℕ => (Q.X m).X (n - (m : ℤ))) :=
  Cofan.mk (((natRowBicomplex Q).total (ComplexShape.down ℤ)).X n)
    (natRowTotalι Q n)

noncomputable def natRowTotalDesc (n : ℤ)
    (s : Cofan (fun m : ℕ => (Q.X m).X (n - (m : ℤ)))) :
    ((natRowBicomplex Q).total (ComplexShape.down ℤ)).X n ⟶ s.pt := by
  classical
  exact (natRowBicomplex Q).totalDesc (c₁₂ := ComplexShape.down ℤ)
    (fun p q h => by
      cases q with
      | negSucc m => exact 0
      | ofNat m =>
          exact (natRowTermIso Q p m).hom ≫
            eqToHom (congrArg (fun p : ℤ => (Q.X m).X p)
              (by change p + (m : ℤ) = n at h; omega)) ≫ s.inj m)

@[reassoc] lemma natRowTotalι_desc (n : ℤ)
    (s : Cofan (fun m : ℕ => (Q.X m).X (n - (m : ℤ)))) (m : ℕ) :
    natRowTotalι Q n m ≫ natRowTotalDesc Q n s = s.inj m := by
  classical
  unfold natRowTotalι natRowTotalDesc
  rw [Category.assoc, HomologicalComplex₂.ι_totalDesc]
  let E := natRowTermIso Q (n - (m : ℤ)) m
  change E.inv ≫ (E.hom ≫
    (eqToHom (congrArg (fun p : ℤ => (Q.X m).X p)
      (by omega : n - (m : ℤ) = n - (m : ℤ))) ≫ s.inj m)) = s.inj m
  simp only [eqToHom_refl, Category.id_comp, ← Category.assoc, E.inv_hom_id]

lemma natRowTotalDesc_unique (n : ℤ)
    (s : Cofan (fun m : ℕ => (Q.X m).X (n - (m : ℤ))))
    (f : ((natRowBicomplex Q).total (ComplexShape.down ℤ)).X n ⟶ s.pt)
    (hf : ∀ m : ℕ, natRowTotalι Q n m ≫ f = s.inj m) :
    f = natRowTotalDesc Q n s := by
  classical
  apply HomologicalComplex₂.total.hom_ext
    (K := natRowBicomplex Q) (c₁₂ := ComplexShape.down ℤ)
  intro p q h
  cases q with
  | negSucc m =>
      exact (natRowTerm_isZero_neg Q p (Int.negSucc m) (by omega)).eq_of_src _ _
  | ofNat m =>
      have hp : p = n - (m : ℤ) := by
        change p + (m : ℤ) = n at h
        omega
      subst p
      let E := natRowTermIso Q (n - (m : ℤ)) m
      have hcoord : natRowTotalι Q n m ≫ f =
          natRowTotalι Q n m ≫ natRowTotalDesc Q n s :=
        (hf m).trans (natRowTotalι_desc Q n s m).symm
      let J := (natRowBicomplex Q).ιTotal (ComplexShape.down ℤ)
        (n - (m : ℤ)) (Int.ofNat m) n h
      change J ≫ f = J ≫ natRowTotalDesc Q n s
      change (E.inv ≫ J) ≫ f = (E.inv ≫ J) ≫ natRowTotalDesc Q n s at hcoord
      exact (cancel_epi E.inv).1
        ((Category.assoc E.inv J f).symm.trans
          (hcoord.trans (Category.assoc E.inv J (natRowTotalDesc Q n s))))

noncomputable def natRowTotalCofanIsColimit (n : ℤ) :
    IsColimit (natRowTotalCofan Q n) :=
  Cofan.IsColimit.mk _ (natRowTotalDesc Q n)
    (natRowTotalι_desc Q n) (natRowTotalDesc_unique Q n)

end HomologicalComplex₂
