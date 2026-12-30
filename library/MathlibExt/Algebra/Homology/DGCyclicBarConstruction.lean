/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DGCyclicBarModels
import MathlibExt.CategoryTheory.Monad.BarAlgebra
import MathlibExt.CategoryTheory.Monoidal.Mod.TensorHom
import MathlibExt.AlgebraicTopology.SimplicialObject.DataRev

/-!
# The cyclic bar of a DG algebra

For a DG algebra `A` over a commutative ring `k`, `dg_cyclic_bar_model` constructs a simplicial
cochain complex with degree-`n` term identified with `A^{⊗(n+1)}`. The faces multiply adjacent
factors; the last face first rotates the last factor to the front with the Koszul sign. Each
degeneracy inserts the unit after the indicated factor.

Sources: J.-L. Loday, *Cyclic Homology*, second edition, §1.1; J. P. May, *The Geometry of
Iterated Loop Spaces*, Chapter 9, Construction 9.6 (the two-sided bar).
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory Monad
open scoped MonObj

namespace MathlibExt.Algebra.Homology.DGCyclicBarModels

universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [MonObj A]

-- Associativity for the right action of the ambient category on left modules.
private def modAssoc (M : Mod C A) (X Y : C) :
    (Mod.tensorLeft ((Mod.tensorLeft M).obj X)).obj Y ≅ (Mod.tensorLeft M).obj (X ⊗ Y) where
  hom := Mod.Hom.mk' (α_ M.X X Y).hom (by
    change ((Mod.tensorLeft ((Mod.tensorLeft M).obj X)).obj Y).mod.smul ≫ _ =
      A ◁ _ ≫ ((Mod.tensorLeft M).obj (X ⊗ Y)).mod.smul
    rw [Mod.tensorLeft_smul ((Mod.tensorLeft M).obj X) Y, Mod.tensorLeft_smul M X,
      Mod.tensorLeft_smul M (X ⊗ Y)]
    monoidal)
  inv := Mod.Hom.mk' (α_ M.X X Y).inv (by
    change ((Mod.tensorLeft M).obj (X ⊗ Y)).mod.smul ≫ _ =
      A ◁ _ ≫ ((Mod.tensorLeft ((Mod.tensorLeft M).obj X)).obj Y).mod.smul
    rw [Mod.tensorLeft_smul M (X ⊗ Y), Mod.tensorLeft_smul ((Mod.tensorLeft M).obj X) Y,
      Mod.tensorLeft_smul M X]
    monoidal)
  hom_inv_id := Mod.hom_ext _ _ (Iso.hom_inv_id _)
  inv_hom_id := Mod.hom_ext _ _ (Iso.inv_hom_id _)

private abbrev shift (A : C) [MonObj A] := Mod.tensorRight (A := A) A

private def unitMap (M : Mod C A) : M ⟶ (shift A).obj M :=
  let f : M ⟶ (shift A).obj M := (Mod.tensorLeftUnitIso M).inv ≫ (Mod.tensorLeft M).map η[A]
  have hf : f.hom = (ρ_ M.X).inv ≫ M.X ◁ η[A] := by
    change (Mod.tensorLeftUnitIso M).inv.hom ≫ M.X ◁ η[A] = _
    rw [Mod.tensorLeftUnitIso_inv_hom]
  Mod.Hom.mk' (M := M) (N := (shift A).obj M) ((ρ_ M.X).inv ≫ M.X ◁ η[A]) (by
    rw [← hf]
    exact f.isModHom.smul_hom)

private def mulMap (M : Mod C A) : (shift A).obj ((shift A).obj M) ⟶ (shift A).obj M :=
  (modAssoc M A A).hom ≫ (Mod.tensorLeft M).map μ[A]

private def appendMonad (A : C) [MonObj A] : Monad (Mod C A) where
  toFunctor := shift A
  «η» := { app := unitMap, naturality := fun {M N} f => by
             apply Mod.hom_ext
             change f.hom ≫ (ρ_ N.X).inv ≫ N.X ◁ η[A] =
               ((ρ_ M.X).inv ≫ M.X ◁ η[A]) ≫ f.hom ▷ A
             simp only [Category.assoc, rightUnitor_inv_naturality_assoc, whisker_exchange] }
  «μ» := { app := mulMap, naturality := fun {M N} f => by
             apply Mod.hom_ext
             change (f.hom ▷ A) ▷ A ≫ (α_ N.X A A).hom ≫ N.X ◁ μ[A] =
               ((α_ M.X A A).hom ≫ M.X ◁ μ[A]) ≫ f.hom ▷ A
             simp only [Category.assoc, associator_naturality_left_assoc, whisker_exchange] }
  assoc M := by
    apply Mod.hom_ext
    change (((α_ M.X A A).hom ≫ M.X ◁ μ[A]) ▷ A) ≫ (α_ M.X A A).hom ≫ M.X ◁ μ[A] =
      ((α_ (M.X ⊗ A) A A).hom ≫ (M.X ⊗ A) ◁ μ[A]) ≫ (α_ M.X A A).hom ≫ M.X ◁ μ[A]
    simp only [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
      associator_naturality_right_assoc, ← whiskerLeft_comp, MonObj.mul_assoc]
    monoidal
  left_unit M := by
    apply Mod.hom_ext
    change ((ρ_ (M.X ⊗ A)).inv ≫ (M.X ⊗ A) ◁ η[A]) ≫
      (α_ M.X A A).hom ≫ M.X ◁ μ[A] = 𝟙 _
    simp only [Category.assoc, associator_naturality_right_assoc, ← whiskerLeft_comp,
      MonObj.mul_one]
    monoidal
  right_unit M := by
    apply Mod.hom_ext
    change (((ρ_ M.X).inv ≫ M.X ◁ η[A]) ▷ A) ≫ (α_ M.X A A).hom ≫ M.X ◁ μ[A] = 𝟙 _
    simp only [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
      ← whiskerLeft_comp, MonObj.one_mul]
    monoidal

private def regularAlg (A : C) [MonObj A] : (appendMonad A).Algebra where
  A := Mod.regular A
  a := Mod.Hom.mk' μ[A] (by
    change ((Mod.tensorLeft (Mod.regular A)).obj A).mod.smul ≫ μ[A] = A ◁ μ[A] ≫ μ[A]
    rw [Mod.tensorLeft_smul]
    change ((α_ A A A).inv ≫ μ[A] ▷ A) ≫ μ[A] = A ◁ μ[A] ≫ μ[A]
    simp [MonObj.mul_assoc])
  unit := Mod.hom_ext _ _ (by
    change ((ρ_ A).inv ≫ A ◁ η[A]) ≫ μ[A] = 𝟙 A
    simp)
  assoc := Mod.hom_ext _ _ (by
    change ((α_ A A A).hom ≫ A ◁ μ[A]) ≫ μ[A] = μ[A] ▷ A ≫ μ[A]
    simp [MonObj.mul_assoc])

private def wrap [BraidedCategory C] (M : Mod C A) : M.X ⊗ A ⟶ M.X :=
  (β_ M.X A).hom ≫ M.mod.smul

variable [SymmetricCategory C]

private def cyclicModule (A : C) [MonObj A] : RightModule (appendMonad A) C :=
  RightModule.mk (Mod.forget A)
    { app := wrap
      naturality := fun {M N} f => by
        change f.hom ▷ A ≫ (β_ N.X A).hom ≫ N.mod.smul = ((β_ M.X A).hom ≫ M.mod.smul) ≫ f.hom
        rw [braiding_naturality_left_assoc, Category.assoc, IsModHom.smul_hom]
        rfl }
    (fun M => by
      change ((ρ_ M.X).inv ≫ M.X ◁ η[A]) ≫ (β_ M.X A).hom ≫ M.mod.smul = 𝟙 _
      simp [ModObj.one_smul_self])
    (fun M => by
      change ((α_ M.X A A).hom ≫ M.X ◁ μ[A]) ≫ (β_ M.X A).hom ≫ M.mod.smul =
        ((β_ (M.X ⊗ A) A).hom ≫ ((Mod.tensorLeft M).obj A).mod.smul) ≫
          (β_ M.X A).hom ≫ M.mod.smul
      rw [Mod.tensorLeft_smul]
      simp only [Category.assoc, braiding_naturality_right_assoc, braiding_naturality_left_assoc,
        ModObj.mul_smul_self, selfLeftAction_actionObj]
      rw [hexagon_forward_assoc, braiding_tensor_left_hom A M.X A]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← braiding_naturality_left_assoc, braiding_tensor_left_hom A M.X A]
      have h : (β_ A A).hom ▷ M.X ≫ (β_ A A).hom ▷ M.X = 𝟙 _ := by
        rw [← comp_whiskerRight, SymmetricCategory.symmetry, id_whiskerRight]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% h,
        Iso.inv_hom_id_assoc])

open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.MonoidalTensorWordModels

variable {k : Type u} [CommRing k]

-- Keep the comparison in left modules: its linearity will identify the cyclic endpoint.
private def coords (A : DGAlgebra k) : (n : ℕ) → (M : Mod (Cochains k) A.X) →
    (monadPow (appendMonad A.X) n).obj M ≅ (Mod.tensorLeft M).obj (tensorPower A.X n)
  | 0, M => (Mod.tensorLeftUnitIso M).symm
  | n + 1, M => coords A n ((shift A.X).obj M) ≪≫ modAssoc M A.X (tensorPower A.X n)

private lemma coords_zero (A : DGAlgebra k) (M : Mod (Cochains k) A.X) :
    (coords A 0 M).hom.hom = (ρ_ M.X).inv := Mod.tensorLeftUnitIso_inv_hom M

private lemma coords_succ (A : DGAlgebra k) (n : ℕ) (M : Mod (Cochains k) A.X) :
    (coords A (n + 1) M).hom.hom = (coords A n ((shift A.X).obj M)).hom.hom ≫
      (α_ M.X A.X (tensorPower A.X n)).hom := rfl

@[reassoc] private lemma coords_nat (A : DGAlgebra k) (n : ℕ) {M N : Mod (Cochains k) A.X}
    (f : M ⟶ N) : ((monadPow (appendMonad A.X) n).map f).hom ≫ (coords A n N).hom.hom =
      (coords A n M).hom.hom ≫ f.hom ▷ (tensorPower A.X n) := by
  induction n generalizing M N with
  | zero => simp only [coords_zero]; exact rightUnitor_inv_naturality f.hom
  | succ n ih =>
    rw [coords_succ, coords_succ, ← Category.assoc]
    rw [show ((monadPow (appendMonad A.X) (n + 1)).map f).hom ≫ _ = _ from
      ih ((shift A.X).map f)]
    simp only [Category.assoc, tensorPower]
    exact congrArg (_ ≫ ·) (associator_naturality_left f.hom A.X (tensorPower A.X n))

-- The split before the final factor of a right-associated power.
private def splitLast (X : Cochains k) : (n : ℕ) → tensorPower X (n + 1) ≅ tensorPower X n ⊗ X
  | 0 => (ρ_ X) ≪≫ (λ_ X).symm
  | n + 1 => whiskerLeftIso X (splitLast X n) ≪≫ (α_ X (tensorPower X n) X).symm

private lemma split_coords (A : DGAlgebra k) (n : ℕ) (M : Mod (Cochains k) A.X) :
    (eqToHom (monadPow_succ_obj_eq (appendMonad A.X) n M)).hom ≫
        (coords A n M).hom.hom ▷ A.X =
      (coords A (n + 1) M).hom.hom ≫ M.X ◁ (splitLast A.X n).hom ≫
        (α_ M.X (tensorPower A.X n) A.X).inv := by
  induction n generalizing M with
  | zero =>
    simp only [eqToHom_refl, Mod.id_hom',
      Category.id_comp, coords_succ, coords_zero, splitLast, Iso.trans_hom, Iso.symm_hom,
      whiskerLeft_comp, tensorPower, Category.assoc]
    monoidal
  | succ n ih =>
    rw [coords_succ A n M, comp_whiskerRight, ← Category.assoc]
    rw [show (eqToHom (monadPow_succ_obj_eq (appendMonad A.X) (n + 1) M)).hom ≫ _ = _ from
      ih ((shift A.X).obj M)]
    rw [coords_succ A (n + 1) M]
    simp only [splitLast, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerLeft_comp,
      tensorPower, Category.assoc]
    apply congrArg (_ ≫ ·)
    change (M.X ⊗ A.X) ◁ _ ≫ _ ≫ _ = (α_ M.X A.X _).hom ≫ _
    rw [← associator_naturality_right_assoc]
    monoidal

private def tailInsert (A : DGAlgebra k) : (n : ℕ) → Fin (n + 1) →
    (tensorPower A.X n ⟶ tensorPower A.X (n + 1))
  | 0, _ => (λ_ _).inv ≫ η[A.X] ▷ _
  | n + 1, i => Fin.cases ((λ_ _).inv ≫ η[A.X] ▷ _)
      (fun j => A.X ◁ tailInsert A n j) i

private lemma insert_eq (A : DGAlgebra k) (n : ℕ) (i : Fin (n + 1)) :
    barDegeneracy A n i = A.X ◁ tailInsert A n i := by
  induction n with
  | zero => simp only [barDegeneracy, tailInsert, id_tensorHom, tensorHom_id]
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change (𝟙 A.X ⊗ₘ ((λ_ _).inv ≫ (η[A.X] ⊗ₘ 𝟙 _))) = A.X ◁ ((λ_ _).inv ≫ η[A.X] ▷ _)
      rw [id_tensorHom, tensorHom_id]
    · change (𝟙 A.X ⊗ₘ barDegeneracy A n j) = A.X ◁ (A.X ◁ tailInsert A n j)
      rw [id_tensorHom, ih]

private lemma eta_start (A : DGAlgebra k) (M : Mod (Cochains k) A.X) (m : ℕ) :
    ((monadPow (appendMonad A.X) m).map (unitMap M)).hom ≫
    (coords A (m + 1) M).hom.hom = (coords A m M).hom.hom ≫
      M.X ◁ ((λ_ (tensorPower A.X m)).inv ≫ η[A.X] ▷ tensorPower A.X m) := by
  rw [coords_succ, coords_nat_assoc A m (unitMap M)]
  apply congrArg (_ ≫ ·)
  change (((ρ_ M.X).inv ≫ M.X ◁ η[A.X]) ▷ _) ≫ _ = _
  simp only [comp_whiskerRight, Category.assoc, whiskerLeft_comp]
  change (ρ_ M.X).inv ▷ _ ≫ (M.X ◁ η[A.X]) ▷ _ ≫ _ = _
  rw [associator_naturality_middle]
  monoidal

private lemma eta_coords (A : DGAlgebra k) (n : ℕ) (i : Fin (n + 1))
    (M : Mod (Cochains k) A.X) :
    (etaAtPos (appendMonad A.X) n i M).hom ≫ (coords A (n + 1) M).hom.hom =
      (coords A n M).hom.hom ≫ M.X ◁ tailInsert A n i := by
  induction n generalizing M with
  | zero => exact eta_start A M 0
  | succ n ih =>
    refine Fin.cases (eta_start A M (n + 1)) (fun j => ?_) i
    have e : etaAtPos (appendMonad A.X) (n + 1) j.succ M =
        etaAtPos (appendMonad A.X) n j ((shift A.X).obj M) :=
      etaAtPos_succ_eq (T := appendMonad A.X) n j M
    rw [e, coords_succ A (n + 1), coords_succ A n M, ← Category.assoc, ih]
    simp only [tailInsert, Fin.cases_succ, Category.assoc]
    exact congrArg (_ ≫ ·) (associator_naturality_right _ _ _)

private lemma mu_start (A : DGAlgebra k) (M : Mod (Cochains k) A.X) (m : ℕ) :
    ((monadPow (appendMonad A.X) m).map (mulMap M)).hom ≫
    (coords A (m + 1) M).hom.hom = (coords A (m + 2) M).hom.hom ≫
      M.X ◁ ((α_ A.X A.X (tensorPower A.X m)).inv ≫ μ[A.X] ▷ (tensorPower A.X m)) := by
  rw [coords_succ A m M, coords_nat_assoc A m (mulMap M), coords_succ A (m + 1) M, coords_succ]
  simp only [Category.assoc]
  apply congrArg (_ ≫ ·)
  change ((α_ M.X A.X A.X).hom ≫ M.X ◁ μ[A.X]) ▷ _ ≫ _ = _
  simp only [comp_whiskerRight, Category.assoc, associator_naturality_middle, whiskerLeft_comp]
  monoidal

private lemma mu_coords (A : DGAlgebra k) (n : ℕ) (i : Fin (n + 1))
    (M : Mod (Cochains k) A.X) :
    (muAtPos (appendMonad A.X) (n + 1) i M).hom ≫ (coords A (n + 1) M).hom.hom =
      (coords A (n + 2) M).hom.hom ≫ M.X ◁ internalFace A n i := by
  induction n generalizing M with
  | zero =>
    obtain rfl : i = 0 := Fin.ext (by omega)
    have e : muAtPos (appendMonad A.X) 1 0 M = (monadPow (appendMonad A.X) 0).map (mulMap M) :=
      muAtPos_zero_eq (T := appendMonad A.X) 0 M
    rw [e]
    simpa only [internalFace, tensorHom_id] using mu_start A M 0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · have e : muAtPos (appendMonad A.X) (n + 1 + 1) 0 M =
          (monadPow (appendMonad A.X) (n + 1)).map (mulMap M) :=
        muAtPos_zero_eq (T := appendMonad A.X) (n + 1) M
      rw [e]
      simpa only [internalFace, Fin.cases_zero, tensorHom_id] using mu_start A M (n + 1)
    · have e : muAtPos (appendMonad A.X) (n + 1 + 1) j.succ M =
          muAtPos (appendMonad A.X) (n + 1) j ((shift A.X).obj M) :=
        muAtPos_succ_eq (T := appendMonad A.X) (n + 1) j M
      rw [e, coords_succ A (n + 1), coords_succ A (n + 2) M, ← Category.assoc, ih]
      simp only [internalFace, Fin.cases_succ, id_tensorHom, Category.assoc]
      exact congrArg (_ ≫ ·) (associator_naturality_right _ _ _)

private def wordEnd (xs : List C) (X : C) : word (xs ++ [X]) ⟶ word xs ⊗ X :=
  (appendIso xs [X]).hom ≫ word xs ◁ (ρ_ X).hom

omit [SymmetricCategory C] in
private lemma wordEnd_cons (Y : C) (xs : List C) (X : C) :
    wordEnd (Y :: xs) X = Y ◁ wordEnd xs X ≫ (α_ Y (word xs) X).inv := by
  simp only [wordEnd, appendIso, word, Iso.trans_hom, tensorIso_hom, Iso.refl_hom,
    id_tensorHom, Iso.symm_hom, whiskerLeft_comp, Category.assoc, associator_inv_naturality_right]

private lemma wordEnd_domain (X : Cochains k) (n : ℕ) :
    tensorPower X (n + 1) = word (List.replicate n X ++ [X]) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (X ⊗ ·) ih

-- Identify the recursive split with the append isomorphism used by the prescribed rotation.
private lemma split_word (X : Cochains k) (n : ℕ) :
    eqToHom (wordEnd_domain X n) ≫ wordEnd (List.replicate n X) X =
      (splitLast X n).hom ≫ eqToHom (tensorPower_eq_word X n) ▷ X := by
  induction n with
  | zero =>
    change 𝟙 _ ≫ (λ_ (X ⊗ 𝟙_ _)).inv ≫ (𝟙_ _) ◁ (ρ_ X).hom =
      ((ρ_ X).hom ≫ (λ_ X).inv) ≫ (𝟙 _ ▷ X)
    simp [leftUnitor_inv_naturality]
  | succ n ih =>
    simp only [List.replicate_succ, wordEnd_cons, splitLast, Iso.trans_hom, whiskerLeftIso_hom,
      Iso.symm_hom, Category.assoc]
    have hin : eqToHom (wordEnd_domain X (n + 1)) = X ◁ eqToHom (wordEnd_domain X n) :=
      (whiskerLeft_eqToHom _ _).symm
    have hout : eqToHom (tensorPower_eq_word X (n + 1)) = X ◁ eqToHom (tensorPower_eq_word X n) :=
      (whiskerLeft_eqToHom _ _).symm
    rw [hin, hout, ← whiskerLeft_comp_assoc, ih, whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_middle]

private lemma rotation_split (X : Cochains k) (n : ℕ) :
    (cyclicRotation X n).hom = (splitLast X n).hom ≫ (β_ (tensorPower X n) X).hom := by
  let e : X ⊗ word (List.replicate n X) = tensorPower X (n + 1) :=
    congrArg (X ⊗ ·) (tensorPower_eq_word X n).symm
  calc
    _ = (eqToHom (wordEnd_domain X n) ≫ wordEnd (List.replicate n X) X) ≫
        (β_ (word (List.replicate n X)) X).hom ≫ eqToHom e := by
      simp only [cyclicRotation, rotateLast, wordEnd, Iso.trans_hom, eqToIso.hom, tensorIso_hom,
        Iso.refl_hom, id_tensorHom, Category.assoc]
    _ = _ := by
      rw [split_word]
      simp only [Category.assoc, braiding_naturality_left_assoc, whiskerLeft_eqToHom,
        eqToHom_trans, eqToHom_refl, Category.comp_id]

-- The two-sided bar counts from the outer action; the cyclic bar counts from the regular
-- module, so reversing the indices places the wraparound face last.
private abbrev barGenerators (A : DGAlgebra k) :=
  (SimplicialObject.Data.mapObj ((evaluation (Discrete PUnit.{1}) (Cochains k)).obj ⟨PUnit.unit⟩)
    (barData (appendMonad A.X) (cyclicModule A.X) (algebraLeftModule (regularAlg A.X)))).rev

private def degreeIso (A : DGAlgebra k) (n : ℕ) :
    (barGenerators A).obj n ≅ tensorPower A.X (n + 1) :=
  (Mod.forget A.X).mapIso (coords A n (Mod.regular A.X))

/-- The zeroth interior face multiplies the first two factors and leaves the tail unchanged. -/
public lemma internalFace_zero (A : DGAlgebra k) (n : ℕ) : internalFace A n 0 =
    (α_ A.X A.X (tensorPower A.X n)).inv ≫ μ[A.X] ▷ tensorPower A.X n := by
  cases n <;> exact congrArg (_ ≫ ·) (tensorHom_id _ _)

private lemma middle (A : DGAlgebra k) (n : ℕ) (i : Fin (n + 1)) :
    (barGenerators A).δ i.castSucc ≫ (degreeIso A n).hom =
      (degreeIso A (n + 1)).hom ≫ internalFace A n i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · have h : (barGenerators A).δ (Fin.castSucc (0 : Fin (n + 1))) =
        ((monadPow (appendMonad A.X) n).map (regularAlg A.X).a).hom := by
      change barFaceApp (R := cyclicModule A.X) (L := algebraLeftModule (regularAlg A.X)) n
        (Fin.castSucc 0).rev ⟨PUnit.unit⟩ = _
      rw [show (Fin.castSucc (0 : Fin (n + 1))).rev = Fin.last (n + 1) by ext; simp]
      exact barFaceApp_left (R := cyclicModule A.X) (L := algebraLeftModule (regularAlg A.X)) n _
    rw [h]
    change ((monadPow (appendMonad A.X) n).map (regularAlg A.X).a).hom ≫
      (coords A n (Mod.regular A.X)).hom.hom =
      (coords A (n + 1) (Mod.regular A.X)).hom.hom ≫ internalFace A n 0
    refine (coords_nat A n (regularAlg A.X).a).trans ?_
    rw [internalFace_zero, coords_succ A n (Mod.regular A.X)]
    simp only [Category.assoc]
    exact congrArg ((coords A n ((shift A.X).obj (Mod.regular A.X))).hom.hom ≫ ·)
      (Iso.hom_inv_id_assoc (α_ A.X A.X (tensorPower A.X n)) (μ[A.X] ▷ tensorPower A.X n)).symm
  · cases n with
    | zero => exact j.elim0
    | succ n =>
      have h : (barGenerators A).δ j.succ.castSucc =
          (muAtPos (appendMonad A.X) (n + 1) j (Mod.regular A.X)).hom := by
        change barFaceApp (R := cyclicModule A.X) (L := algebraLeftModule (regularAlg A.X))
          (n + 1) j.succ.castSucc.rev ⟨PUnit.unit⟩ = _
        rw [Fin.rev_castSucc, Fin.rev_succ]
        refine (barFaceApp_middle (R := cyclicModule A.X) (L := algebraLeftModule (regularAlg A.X))
          (n + 1) j.rev ⟨PUnit.unit⟩).trans ?_
        change (muAtPos (appendMonad A.X) (n + 1) j.rev.rev (Mod.regular A.X)).hom = _
        rw [Fin.rev_rev]
      rw [h]
      change (muAtPos (appendMonad A.X) (n + 1) j (Mod.regular A.X)).hom ≫
        (coords A (n + 1) (Mod.regular A.X)).hom.hom =
          (coords A (n + 2) (Mod.regular A.X)).hom.hom ≫ (𝟙 A.X ⊗ₘ internalFace A n j)
      refine (mu_coords A n j (Mod.regular A.X)).trans ?_
      exact congrArg ((coords A (n + 2) (Mod.regular A.X)).hom.hom ≫ ·)
        (id_tensorHom A.X (internalFace A n j)).symm

private lemma wrapped (A : DGAlgebra k) (n : ℕ) :
    (barGenerators A).δ (Fin.last (n + 1)) ≫ (degreeIso A n).hom =
      (degreeIso A (n + 1)).hom ≫ (cyclicRotation A.X (n + 1)).hom ≫ internalFace A n 0 := by
  let M := Mod.regular A.X
  have h : (barGenerators A).δ (Fin.last (n + 1)) =
      rightActionPow (appendMonad A.X) (cyclicModule A.X) n M := by
    change barFaceApp (R := cyclicModule A.X) (L := algebraLeftModule (regularAlg A.X)) n
      (Fin.last (n + 1)).rev ⟨PUnit.unit⟩ = _
    rw [Fin.rev_last]
    exact barFaceApp_right (R := cyclicModule A.X) (L := algebraLeftModule (regularAlg A.X)) n _
  rw [h, rightActionPow_eq, Category.assoc]
  have w := (cyclicModule A.X).action.naturality (coords A n M).hom
  change (coords A n M).hom.hom ▷ A.X ≫ wrap ((Mod.tensorLeft M).obj (tensorPower A.X n)) =
    wrap ((monadPow (appendMonad A.X) n).obj M) ≫ (coords A n M).hom.hom at w
  change (eqToHom (monadPow_succ_obj_eq (appendMonad A.X) n M)).hom ≫
    wrap ((monadPow (appendMonad A.X) n).obj M) ≫ (coords A n M).hom.hom = _
  rw [← w, ← Category.assoc, split_coords A n M, rotation_split, internalFace_zero]
  have hs : (splitLast A.X (n + 1)).hom = A.X ◁ (splitLast A.X n).hom ≫
      (α_ A.X (tensorPower A.X n) A.X).inv := rfl
  rw [hs]
  simp only [Category.assoc, wrap, Mod.tensorLeft_smul]
  rfl

end MathlibExt.Algebra.Homology.DGCyclicBarModels

namespace WantedExt.AlgebraicGeometry.DGCyclicBarModelsWanted

open MathlibExt.Algebra.Homology DGCyclicBarModels

universe u

/-- **The cyclic bar construction of a DG algebra.** For a commutative ring $k$ and a DG algebra
$A$ over $k$ (a monoid in cochain complexes of $k$-modules): a simplicial cochain complex whose
term in degree $n$ is identified with $A^{\otimes (n+1)}$, under which, counting factors from
$0$, the faces $d_0, \dots, d_{n+1}$ from degree $n + 1$ to degree $n$ are: $d_i$ for $i \le n$
multiplies the factors $i$ and $i + 1$, and $d_{n+1}$ first moves the last factor to the front by
the Koszul-signed braiding and then multiplies the first two factors; the degeneracy $s_i$
($i \le n$) from degree $n$ to degree $n + 1$ inserts the unit after the factor $i$
(`CyclicBarModel A`). -/
public def dg_cyclic_bar_model (k : Type u) [CommRing k] (A : DGAlgebra k) :
  CyclicBarModel A where
  simplicial := (barGenerators A).toSimplicialObject
  termIso := degreeIso A
  face_eq n i := by
    rw [SimplicialObject.δ_def, SimplicialObject.Data.toSimplicialObject_map_δ]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [DGCyclicBarModels.barFace, Fin.lastCases_last] using wrapped A n
    · simpa only [DGCyclicBarModels.barFace, Fin.lastCases_castSucc] using middle A n j
  degeneracy_eq n i := by
    rw [SimplicialObject.σ_def, SimplicialObject.Data.toSimplicialObject_map_σ, insert_eq]
    change (etaAtPos (appendMonad A.X) n i.rev.rev (Mod.regular A.X)).hom ≫ _ = _
    rw [Fin.rev_rev]
    exact eta_coords A n i (Mod.regular A.X)

end WantedExt.AlgebraicGeometry.DGCyclicBarModelsWanted
