/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.Algebra.Homology.TotalComplexUpNat
public import Mathlib.Algebra.Homology.Single

/-!
# Totals of cochain bicomplexes concentrated in outer degree zero

Let C be preadditive with a zero object and finite coproducts. Put a nonnegative cochain complex
A in outer degree zero of a bicomplex B, with every other outer column zero. The inclusion of the
(0,n) summand and the projection onto it are inverse cochain maps A ≅ Tot(B). These maps and the
resulting total isomorphism are natural in A.
-/

/-
Author: @junekim623, Muse.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open _root_.CategoryTheory CategoryTheory Category Limits

namespace HomologicalComplex₂

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasFiniteCoproducts C]

/-- Let C be preadditive with a zero object and A a nonnegative cochain complex. The bicomplex
singleColumnUpNat A has column A in outer degree zero and zero columns in positive outer degrees.
Its outer differentials are zero. -/
noncomputable abbrev singleColumnUpNat
    (A : HomologicalComplex C (ComplexShape.up ℕ)) :
    HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  ((HomologicalComplex.single _ _ 0).obj A)

/-- Let C be preadditive with a zero object and finite coproducts, and let A be a nonnegative
cochain complex. Write B = singleColumnUpNat A. For i, j ∈ ℕ with j = i + 1, the summand
inclusion ι_{0,i} into Tot(B) followed by the total differential d_i^j equals the column
differential B_{0,i} → B_{0,j} followed by ι_{0,j}. -/
private lemma ιTotal_comp_total_d_singleColumnUpNat
    (A : HomologicalComplex C (ComplexShape.up ℕ)) {i j : ℕ}
    (hij : (ComplexShape.up ℕ).Rel i j) :
    (singleColumnUpNat A).ιTotal (ComplexShape.up ℕ) 0 i i (Nat.zero_add i) ≫
        ((singleColumnUpNat A).total (ComplexShape.up ℕ)).d i j =
      ((singleColumnUpNat A).X 0).d i j ≫
        (singleColumnUpNat A).ιTotal (ComplexShape.up ℕ) 0 j j (Nat.zero_add j) := by
  rw [HomologicalComplex₂.total_d, Preadditive.comp_add,
    (singleColumnUpNat A).ι_D₁, (singleColumnUpNat A).ι_D₂]
  have hD₁ : (singleColumnUpNat A).d₁ (ComplexShape.up ℕ) 0 i j = 0 := by
    rw [(singleColumnUpNat A).d₁_eq (ComplexShape.up ℕ)
        (show (ComplexShape.up ℕ).Rel 0 1 from rfl) i j (by simp at hij ⊢; omega),
      HomologicalComplex.single_obj_d, HomologicalComplex.zero_f, zero_comp, smul_zero]
  have hε₂ : ComplexShape.ε₂ (ComplexShape.up ℕ)
      (ComplexShape.up ℕ) (ComplexShape.up ℕ) (0, i) = 1 := by
    simp
  rw [hD₁, zero_add, (singleColumnUpNat A).d₂_eq (ComplexShape.up ℕ) 0 hij j (Nat.zero_add j),
    hε₂, one_smul]

/-- Let C be preadditive with a zero object and finite coproducts. For a nonnegative cochain complex
A, let B = singleColumnUpNat A. The cochain map A → Tot(B) has degree-n component the canonical
identification A_n → B_{0,n} followed by the summand inclusion ι_{0,n}. -/
noncomputable def fromSingleColumnUpNat
    (A : HomologicalComplex C (ComplexShape.up ℕ)) :
    A ⟶ (singleColumnUpNat A).total (ComplexShape.up ℕ) where
  f n :=
    ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) (0 : ℕ) A).inv.f n) ≫
      (singleColumnUpNat A).ιTotal (ComplexShape.up ℕ) 0 n n (by simp)
  comm' i j hij := by
    rw [Category.assoc, ιTotal_comp_total_d_singleColumnUpNat A hij, ← Category.assoc,
      HomologicalComplex.Hom.comm, Category.assoc]

/-- Let C be preadditive with a zero object and finite coproducts, A a nonnegative cochain complex
and q ∈ ℕ. Write B = singleColumnUpNat A. Let φ : Tot(B)_q → A_q be the map out of the total
coproduct that is the canonical identification B_{0,q} → A_q on the (0,q) summand and zero on the
summands with positive outer degree. Then ι_{0,q} ≫ φ is the degree-q component of the canonical
isomorphism from the column-zero single complex to A. -/
private lemma ιTotal_comp_totalDesc_singleColumnUpNat
    (A : HomologicalComplex C (ComplexShape.up ℕ)) (q : ℕ) :
    (singleColumnUpNat A).ιTotal (ComplexShape.up ℕ) 0 q q (Nat.zero_add q) ≫
      (singleColumnUpNat A).totalDesc (fun i₁ i₂ hi =>
        if h : i₁ = 0 then
          (((singleColumnUpNat A).XIsoOfEq h).hom.f i₂) ≫
            ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) (0 : ℕ) A).hom.f i₂) ≫
            (A.XIsoOfEq (by subst h; simpa using hi)).hom
        else 0) =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 A).hom.f q := by
  rw [HomologicalComplex₂.ι_totalDesc]
  simp only [dite_eq_left rfl, HomologicalComplex.XIsoOfEq_rfl,
    Iso.refl_hom, HomologicalComplex.id_f, Category.id_comp]
  exact Category.comp_id _

/-- Let C be preadditive with a zero object and finite coproducts. For a nonnegative cochain complex
A, let B = singleColumnUpNat A. The cochain map Tot(B) → A restricts on bidegree (0,n) to the
canonical identification B_{0,n} → A_n and sends all summands with positive outer degree to
zero. -/
noncomputable def toSingleColumnUpNat
    (A : HomologicalComplex C (ComplexShape.up ℕ)) :
    (singleColumnUpNat A).total (ComplexShape.up ℕ) ⟶ A where
  f n :=
    (singleColumnUpNat A).totalDesc (fun i₁ i₂ hi =>
      if h : i₁ = 0 then
        (((singleColumnUpNat A).XIsoOfEq h).hom.f i₂) ≫
          ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) (0 : ℕ) A).hom.f i₂) ≫
          (A.XIsoOfEq (by subst h; simpa using hi)).hom
      else 0)
  comm' i j hij := by
    apply HomologicalComplex₂.total.hom_ext
    intro p q hpq
    by_cases hp : p = 0
    · subst hp
      have hq : q = i := by simpa using hpq
      subst hq
      rw [← Category.assoc, ιTotal_comp_totalDesc_singleColumnUpNat, ← Category.assoc,
        ιTotal_comp_total_d_singleColumnUpNat A hij, Category.assoc,
        ιTotal_comp_totalDesc_singleColumnUpNat]
      exact (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) (0 : ℕ) A).hom.comm q j
    · have hZ : IsZero (((singleColumnUpNat A).X p).X q) :=
        Functor.map_isZero (HomologicalComplex.eval _ _ q)
          (HomologicalComplex.isZero_single_obj_X _ _ _ _ hp)
      exact IsZero.eq_of_src hZ _ _

/-- Let C be preadditive with a zero object and finite coproducts. For a nonnegative cochain complex
A and q ∈ ℕ, the inclusion ι_{0,q} into Tot(singleColumnUpNat A) followed by the degree-q
projection to A is the degree-q component of the canonical isomorphism from the column-zero single
complex to A. -/
@[reassoc]
theorem ιTotal_comp_toSingleColumnUpNat
    (A : HomologicalComplex C (ComplexShape.up ℕ)) (q : ℕ) :
    (singleColumnUpNat A).ιTotal (ComplexShape.up ℕ) 0 q q
        (Nat.zero_add q) ≫
      (toSingleColumnUpNat A).f q =
        (HomologicalComplex.singleObjXSelf
          (ComplexShape.up ℕ) 0 A).hom.f q :=
  ιTotal_comp_totalDesc_singleColumnUpNat A q

theorem fromSingleColumnUpNat_toSingleColumnUpNat
    (A : HomologicalComplex C (ComplexShape.up ℕ)) :
    fromSingleColumnUpNat A ≫ toSingleColumnUpNat A = 𝟙 A := by
  apply HomologicalComplex.Hom.ext
  funext n
  have hfrom : (fromSingleColumnUpNat A).f n =
      ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) (0 : ℕ) A).inv.f n) ≫
        (singleColumnUpNat A).ιTotal (ComplexShape.up ℕ) 0 n n (by simp) :=
    rfl
  have hinv : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) (0 : ℕ) A).inv.f n ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) (0 : ℕ) A).hom.f n =
      𝟙 (A.X n) := by
    have hE := Iso.inv_hom_id
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) (0 : ℕ) A)
    have hEf := congrArg (fun φ => φ.f n) hE
    exact hEf
  rw [HomologicalComplex.comp_f, HomologicalComplex.id_f, hfrom, Category.assoc,
    ιTotal_comp_toSingleColumnUpNat]
  exact hinv

theorem toSingleColumnUpNat_fromSingleColumnUpNat
    (A : HomologicalComplex C (ComplexShape.up ℕ)) :
    toSingleColumnUpNat A ≫ fromSingleColumnUpNat A =
      𝟙 ((singleColumnUpNat A).total (ComplexShape.up ℕ)) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  by_cases hp : p = 0
  · subst hp
    have hq : n = q := by simpa using hpq.symm
    subst hq
    let E := HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) (0 : ℕ) A
    have hfrom : (fromSingleColumnUpNat A).f n =
        E.inv.f n ≫
          (singleColumnUpNat A).ιTotal
            (ComplexShape.up ℕ) 0 n n hpq :=
      rfl
    have hEiso : E.hom ≫ E.inv = 𝟙 _ := Iso.hom_inv_id E
    have hEcomp0 := congrArg (fun φ => φ.f n) hEiso
    have hEf : E.hom.f n ≫ E.inv.f n = 𝟙 _ := by
      simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using hEcomp0
    rw [HomologicalComplex.comp_f, HomologicalComplex.id_f, Category.comp_id,
      ιTotal_comp_toSingleColumnUpNat_assoc, hfrom, ← Category.assoc, hEf, Category.id_comp]
  · have hZ : Limits.IsZero ((((singleColumnUpNat A).X p).X q)) :=
      Functor.map_isZero (HomologicalComplex.eval _ _ q)
        (HomologicalComplex.isZero_single_obj_X _ _ _ _ hp)
    exact Limits.IsZero.eq_of_src hZ _ _

/-- Let C be preadditive with a zero object and finite coproducts. For a nonnegative cochain complex
A, Tot(singleColumnUpNat A) ≅ A. Its forward map is toSingleColumnUpNat A and its inverse is
fromSingleColumnUpNat A. -/
noncomputable def singleColumnUpNatTotalIso
    (A : HomologicalComplex C (ComplexShape.up ℕ)) :
    (singleColumnUpNat A).total (ComplexShape.up ℕ) ≅ A where
  hom := toSingleColumnUpNat A
  inv := fromSingleColumnUpNat A
  hom_inv_id := toSingleColumnUpNat_fromSingleColumnUpNat A
  inv_hom_id := fromSingleColumnUpNat_toSingleColumnUpNat A

/-- Let C be preadditive with a zero object. The functor singleColumnFunctorUpNat places a
nonnegative cochain complex A in outer degree zero, with all other columns zero, and sends a
cochain map to its degree-zero outer component. -/
noncomputable abbrev singleColumnFunctorUpNat :
    HomologicalComplex C (ComplexShape.up ℕ) ⥤
      HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  HomologicalComplex.single
    (HomologicalComplex C (ComplexShape.up ℕ)) (ComplexShape.up ℕ) 0

set_option backward.isDefEq.respectTransparency false in
/-- Let C be preadditive with a zero object and finite coproducts. For a map f : A → B of
nonnegative cochain complexes, let e_A and e_B be the column-zero total isomorphisms. Then
Tot(singleColumnFunctorUpNat(f)) ≫ e_B.hom = e_A.hom ≫ f. -/
theorem singleColumnUpNatTotalIso_hom_naturality
    {A B : HomologicalComplex C (ComplexShape.up ℕ)} (f : A ⟶ B) :
    HomologicalComplex₂.total.map (singleColumnFunctorUpNat.map f)
          (ComplexShape.up ℕ) ≫
        (singleColumnUpNatTotalIso B).hom =
      (singleColumnUpNatTotalIso A).hom ≫ f := by
  dsimp only [singleColumnFunctorUpNat, singleColumnUpNatTotalIso]
  apply HomologicalComplex.Hom.ext
  funext n
  apply HomologicalComplex₂.total.hom_ext
  intro p q h
  cases p with
  | zero =>
      have hq : q = n := by simpa using h
      subst q
      simp only [HomologicalComplex.comp_f,
        HomologicalComplex₂.ιTotal_map_assoc]
      change (((HomologicalComplex.single
          (HomologicalComplex C (ComplexShape.up ℕ))
          (ComplexShape.up ℕ) 0).map f).f 0).f n ≫
            ((singleColumnUpNat B).ιTotal (ComplexShape.up ℕ) 0 n n
                (Nat.zero_add n) ≫ (toSingleColumnUpNat B).f n) =
        (singleColumnUpNat A).ιTotal (ComplexShape.up ℕ) 0 n n
            (Nat.zero_add n) ≫ ((toSingleColumnUpNat A).f n ≫ f.f n)
      rw [ιTotal_comp_toSingleColumnUpNat,
        ιTotal_comp_toSingleColumnUpNat_assoc]
      rw [HomologicalComplex.single_map_f_self]
      simp only [HomologicalComplex.comp_f]
      have hinv := congrArg (fun φ ↦ φ.f n)
        (Iso.inv_hom_id
          (HomologicalComplex.singleObjXSelf
            (ComplexShape.up ℕ) 0 B))
      simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f]
        at hinv
      rw [← Category.assoc
          ((HomologicalComplex.singleObjXSelf
            (ComplexShape.up ℕ) 0 A).hom.f n)
          (f.f n)
          ((HomologicalComplex.singleObjXSelf
            (ComplexShape.up ℕ) 0 B).inv.f n)]
      rw [Category.assoc
          ((HomologicalComplex.singleObjXSelf
            (ComplexShape.up ℕ) 0 A).hom.f n ≫ f.f n)
          ((HomologicalComplex.singleObjXSelf
            (ComplexShape.up ℕ) 0 B).inv.f n)
          ((HomologicalComplex.singleObjXSelf
            (ComplexShape.up ℕ) 0 B).hom.f n),
        hinv, Category.comp_id]
  | succ p =>
      have hZ : IsZero (((singleColumnUpNat A).X (p + 1)).X q) :=
        Functor.map_isZero (HomologicalComplex.eval _ _ q)
          (HomologicalComplex.isZero_single_obj_X _ _ _ _
            (Nat.succ_ne_zero p))
      exact hZ.eq_of_src _ _

/-- Let C be preadditive with a zero object and finite coproducts. The composite functor placing a
nonnegative cochain complex in outer degree zero and then totalizing is naturally isomorphic to
the identity. Its component at A is singleColumnUpNatTotalIso A. -/
noncomputable def singleColumnTotalNatIsoUpNat :
    singleColumnFunctorUpNat (C := C) ⋙
        HomologicalComplex₂.totalFunctor C (ComplexShape.up ℕ)
          (ComplexShape.up ℕ) (ComplexShape.up ℕ) ≅
      𝟭 (HomologicalComplex C (ComplexShape.up ℕ)) :=
  NatIso.ofComponents singleColumnUpNatTotalIso
    singleColumnUpNatTotalIso_hom_naturality

end HomologicalComplex₂

end
