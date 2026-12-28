/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua (with Codex assistance)
module

public import MathlibExt.Algebra.Homology.NonnegativeCofreeCycles
public import MathlibExt.Algebra.Homology.CartanEilenberg.FunctorialInjectiveResolution
public import MathlibExt.Algebra.Category.ModuleCat.FieldInjective
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public meta import Mathlib.Tactic.Ext
public meta import Mathlib.Tactic.NormNum

/-!
# F₂ values in a cofree resolution

The native identity disk tests both augmentation coordinates and the
quotient sign. A degree-two single complex has nonzero second right-derived
cycles₀, computed through the supplied cofree resolution. The same model
also constructs an integer-grid CE record with its actual augmentation.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex.Cofree

namespace NonnegativeCofreeTests

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev k := ZMod 2
abbrev C := ModuleCat k
abbrev V : C := ModuleCat.of k k

local instance : ∀ W : C, Injective W := by
  intro W
  let A : ModuleCat (ZMod 2) := W
  change Injective A
  exact @ModuleCat.injective_of_divisionRing (ZMod 2)
    (inferInstance : DivisionRing (ZMod 2)) A

private lemma vector_neg_self (W : C) (x : W) : -x = x :=
  ZModModule.neg_eq_self x

private lemma sign_cases (n : ℕ) : sign n = 1 ∨ sign n = -1 := by
  induction n with
  | zero => exact Or.inl sign_zero
  | succ n ih =>
      rcases ih with h | h
      · exact Or.inr (by rw [sign_succ, h])
      · exact Or.inl (by rw [sign_succ, h]; simp)

theorem signIso_hom_eq_id (W : C) (n : ℕ) : (signIso (C := C) W n).hom = 𝟙 W := by
  rcases sign_cases n with h | h
  · simp only [signIso, h, one_smul]
  · simp only [signIso, h, neg_one_zsmul]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change -x = x
    exact vector_neg_self W x

abbrev disk : CochainComplex C ℕ :=
  HomologicalComplex.double (𝟙 V) (show (ComplexShape.up ℕ).Rel 0 1 by rfl)

def diskZeroIso : disk.X 0 ≅ V :=
  HomologicalComplex.doubleXIso₀ (𝟙 V) (show (ComplexShape.up ℕ).Rel 0 1 by rfl)

def diskOneIso : disk.X 1 ≅ V :=
  HomologicalComplex.doubleXIso₁ (𝟙 V) (show (ComplexShape.up ℕ).Rel 0 1 by rfl) (by decide)

private theorem disk_transport_d :
    diskZeroIso.inv ≫ disk.d 0 1 ≫ diskOneIso.hom = 𝟙 V := by
  have h : disk.d 0 1 = diskZeroIso.hom ≫ 𝟙 V ≫ diskOneIso.inv :=
    HomologicalComplex.double_d (𝟙 V) (show (ComplexShape.up ℕ).Rel 0 1 by rfl) (by decide)
  exact (congrArg (fun f => diskZeroIso.inv ≫ f ≫ diskOneIso.hom) h).trans
    (by simp only [Category.assoc, Category.id_comp, Iso.inv_hom_id_assoc, Iso.inv_hom_id])

private theorem apply_one_of_eq_id {f : V ⟶ V} (h : f = 𝟙 V) : f (1 : k) = 1 :=
  (congrArg (fun g : V ⟶ V => g.hom (1 : k)) h).trans (ModuleCat.id_apply V (1 : k))

example : (diskZeroIso.inv ≫ (etaObj (C := C) disk).f 0 ≫
    (biprod.fst : (disk.X 0 ⊞ disk.X 1) ⟶ disk.X 0) ≫ diskZeroIso.hom) (1 : k) = 1 := by
  let a : disk.X 0 ⟶ (disk.X 0 ⊞ disk.X 1) := (etaObj (C := C) disk).f 0
  let p : (disk.X 0 ⊞ disk.X 1) ⟶ disk.X 0 := biprod.fst
  let e := diskZeroIso.hom
  have hp : a ≫ p = 𝟙 (disk.X 0) :=
    desc_f_fst (X := disk) (Y := disk) (fun n => 𝟙 (disk.X n)) 0
  have h : a ≫ (p ≫ e) = e :=
    (Category.assoc a p e).symm.trans
      ((congrArg (fun g => g ≫ e) hp).trans (Category.id_comp e))
  exact apply_one_of_eq_id
    ((congrArg (fun g => diskZeroIso.inv ≫ g) h).trans diskZeroIso.inv_hom_id)

example : (diskZeroIso.inv ≫ (etaObj (C := C) disk).f 0 ≫
    (biprod.snd : (disk.X 0 ⊞ disk.X 1) ⟶ disk.X 1) ≫ diskOneIso.hom) (1 : k) = 1 := by
  let a : disk.X 0 ⟶ (disk.X 0 ⊞ disk.X 1) := (etaObj (C := C) disk).f 0
  let p : (disk.X 0 ⊞ disk.X 1) ⟶ disk.X 1 := biprod.snd
  let e := diskOneIso.hom
  have ha : a = biprod.lift (𝟙 (disk.X 0)) (disk.d 0 1) := etaObj_f disk 0
  have hp : a ≫ p = disk.d 0 1 :=
    (congrArg (fun g => g ≫ p) ha).trans (biprod.lift_snd _ _)
  have h : a ≫ (p ≫ e) = disk.d 0 1 ≫ e :=
    (Category.assoc a p e).symm.trans (congrArg (fun g => g ≫ e) hp)
  exact apply_one_of_eq_id
    ((congrArg (fun g => diskZeroIso.inv ≫ g) h).trans disk_transport_d)

example : diskZeroIso.inv ≫ (etaObj (C := C) disk).f 0 ≫ (piObj (C := C) disk).f 0 = 0 := by
  have h : (etaObj (C := C) disk).f 0 ≫ (piObj (C := C) disk).f 0 = 0 :=
    congrArg (fun f : disk ⟶ sigmaObj disk => f.f 0) (etaObj_piObj disk)
  exact (congrArg (fun f => diskZeroIso.inv ≫ f) h).trans comp_zero

example : (diskZeroIso.inv ≫
    (biprod.inl : disk.X 0 ⟶ (disk.X 0 ⊞ disk.X 1)) ≫ (piObj (C := C) disk).f 0 ≫
      diskOneIso.hom) (1 : k) = 1 := by
  let i : disk.X 0 ⟶ (disk.X 0 ⊞ disk.X 1) := biprod.inl
  let p : (disk.X 0 ⊞ disk.X 1) ⟶ disk.X 1 := (piObj (C := C) disk).f 0
  let a := diskZeroIso.inv
  let b := diskOneIso.hom
  let d := disk.d 0 1
  have hp : i ≫ p = -d := biprod.inl_desc (-d) (𝟙 (disk.X 1))
  have hneg : a ≫ (-d) ≫ b = -(a ≫ d ≫ b) :=
    (congrArg (fun g => a ≫ g) (Preadditive.neg_comp d b)).trans
      (Preadditive.comp_neg a (d ≫ b))
  have h : a ≫ i ≫ p ≫ b = -(𝟙 V) :=
    (congrArg (fun g => a ≫ g)
      ((Category.assoc i p b).symm.trans (congrArg (fun g => g ≫ b) hp))).trans
      (hneg.trans (congrArg Neg.neg disk_transport_d))
  have hv : (-(𝟙 V) : V ⟶ V).hom (1 : k) = 1 := vector_neg_self V (1 : k)
  exact (congrArg (fun f : V ⟶ V => f.hom (1 : k)) h).trans hv

example (r : ℕ) : (signIso (C := C) V (triangular r)).hom = 𝟙 V := signIso_hom_eq_id V _

abbrev degreeTwoSingle : CochainComplex C ℕ :=
  (HomologicalComplex.single C (ComplexShape.up ℕ) 2).obj V

def actualSecondDerivedIso :
    ((cyclesZeroFunctor (C := C)).rightDerived 2).obj degreeTwoSingle ≅ V :=
  rightDerivedCyclesZeroIso degreeTwoSingle 2 ≪≫
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 2 V

theorem actualSecondDerived_nonzero :
    ¬ IsZero (((cyclesZeroFunctor (C := C)).rightDerived 2).obj degreeTwoSingle) := by
  intro h
  have hz : IsZero V := h.of_iso actualSecondDerivedIso.symm
  have he : (𝟙 V) = 0 := hz.eq_of_src _ _
  have hv : (1 : k) = 0 := congrArg (fun f : V ⟶ V => f.hom (1 : k)) he
  exact one_ne_zero hv

abbrev outerSingle : CochainComplex (CochainComplex C ℕ) ℤ :=
  (HomologicalComplex.single (CochainComplex C ℕ) (ComplexShape.up ℤ) 0).obj degreeTwoSingle

def actualCE : CartanEilenbergResolutionInt outerSingle.op :=
  (stepModel (C := C)).ceResolutionInt outerSingle

example (p : ℤ) : (actualCE.homologyAug p).f 0 = homologyMap actualCE.aug p :=
  actualCE.homology_aug_zero p

example (p : ℤ) : (actualCE.boundariesAug p).f 0 = boundariesMap actualCE.aug p :=
  actualCE.boundaries_aug_zero p

example (q : ℤ) : IsZero ((actualCE.bicomplex.X 1).X q) := by
  apply actualCE.col_zero 1 _ q
  exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 degreeTwoSingle
    1 (by decide)).op

end NonnegativeCofreeTests
