/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SBISequence

/-!
# Additive morphisms of SBI diagrams

The ordinary and cyclic component maps determine addition, subtraction and scalar
multiplication of SBI morphisms. All three naturality squares remain linear in these
maps. Evaluation at any degree therefore gives an additive functor.
-/

@[expose] public section

set_option autoImplicit false

universe u v

namespace CategoryTheory.NatSBIDiagram

open CategoryTheory.Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The two component families of an SBI morphism. -/
def components (D E : NatSBIDiagram (A := C)) (f : D ⟶ E) :
    (∀ n, D.H n ⟶ E.H n) × (∀ n, D.HC n ⟶ E.HC n) :=
  (f.hMap, f.hcMap)

/-- Both component families jointly determine the SBI morphism. -/
lemma components_injective (D E : NatSBIDiagram (A := C)) :
    Function.Injective (components D E) := by
  intro f g h
  apply hom_ext f g
  · intro n
    exact congrArg
      (fun x : (∀ m, D.H m ⟶ E.H m) × (∀ m, D.HC m ⟶ E.HC m) => x.1 n) h
  · intro n
    exact congrArg
      (fun x : (∀ m, D.H m ⟶ E.H m) × (∀ m, D.HC m ⟶ E.HC m) => x.2 n) h

/-- The zero morphism has zero ordinary and cyclic component maps. -/
instance homZero (D E : NatSBIDiagram (A := C)) : Zero (D ⟶ E) where
  zero :=
    { hMap := fun _ => 0
      hcMap := fun _ => 0
      I_naturality := fun _ => by simp
      S_naturality := fun _ => by simp
      B_naturality := fun _ => by simp }

/-- Addition retains the sums of the two component families. -/
instance homAdd (D E : NatSBIDiagram (A := C)) : Add (D ⟶ E) where
  add f g :=
    { hMap := fun n => f.hMap n + g.hMap n
      hcMap := fun n => f.hcMap n + g.hcMap n
      I_naturality := fun n => by
        simp only [comp_add, add_comp, f.I_naturality, g.I_naturality]
      S_naturality := fun n => by
        simp only [comp_add, add_comp, f.S_naturality, g.S_naturality]
      B_naturality := fun n => by
        simp only [comp_add, add_comp, f.B_naturality, g.B_naturality] }

/-- Negation retains the negatives of the component maps. -/
instance homNeg (D E : NatSBIDiagram (A := C)) : Neg (D ⟶ E) where
  neg f :=
    { hMap := fun n => -f.hMap n
      hcMap := fun n => -f.hcMap n
      I_naturality := fun n => by simp only [comp_neg, neg_comp, f.I_naturality]
      S_naturality := fun n => by simp only [comp_neg, neg_comp, f.S_naturality]
      B_naturality := fun n => by simp only [comp_neg, neg_comp, f.B_naturality] }

/-- Subtraction retains the differences of the component maps. -/
instance homSub (D E : NatSBIDiagram (A := C)) : Sub (D ⟶ E) where
  sub f g :=
    { hMap := fun n => f.hMap n - g.hMap n
      hcMap := fun n => f.hcMap n - g.hcMap n
      I_naturality := fun n => by
        simp only [comp_sub, sub_comp, f.I_naturality, g.I_naturality]
      S_naturality := fun n => by
        simp only [comp_sub, sub_comp, f.S_naturality, g.S_naturality]
      B_naturality := fun n => by
        simp only [comp_sub, sub_comp, f.B_naturality, g.B_naturality] }

/-- Natural scalar multiplication acts on both component families. -/
instance homNatSMul (D E : NatSBIDiagram (A := C)) : SMul ℕ (D ⟶ E) where
  smul a f :=
    { hMap := fun n => a • f.hMap n
      hcMap := fun n => a • f.hcMap n
      I_naturality := fun n => by simp only [comp_nsmul, nsmul_comp, f.I_naturality]
      S_naturality := fun n => by simp only [comp_nsmul, nsmul_comp, f.S_naturality]
      B_naturality := fun n => by simp only [comp_nsmul, nsmul_comp, f.B_naturality] }

/-- Integer scalar multiplication acts on both component families. -/
instance homIntSMul (D E : NatSBIDiagram (A := C)) : SMul ℤ (D ⟶ E) where
  smul a f :=
    { hMap := fun n => a • f.hMap n
      hcMap := fun n => a • f.hcMap n
      I_naturality := fun n => by simp only [comp_zsmul, zsmul_comp, f.I_naturality]
      S_naturality := fun n => by simp only [comp_zsmul, zsmul_comp, f.S_naturality]
      B_naturality := fun n => by simp only [comp_zsmul, zsmul_comp, f.B_naturality] }

/-- The ordinary component of zero is zero in every degree. -/
@[simp] lemma zero_hMap (D E : NatSBIDiagram (A := C)) (n : ℕ) :
    (0 : D ⟶ E).hMap n = 0 := rfl

/-- The cyclic component of zero is zero in every degree. -/
@[simp] lemma zero_hcMap (D E : NatSBIDiagram (A := C)) (n : ℕ) :
    (0 : D ⟶ E).hcMap n = 0 := rfl

/-- The ordinary component of a sum is the component sum. -/
@[simp] lemma add_hMap {D E : NatSBIDiagram (A := C)} (f g : D ⟶ E) (n : ℕ) :
    (f + g).hMap n = f.hMap n + g.hMap n := rfl

/-- The cyclic component of a sum is the component sum. -/
@[simp] lemma add_hcMap {D E : NatSBIDiagram (A := C)} (f g : D ⟶ E) (n : ℕ) :
    (f + g).hcMap n = f.hcMap n + g.hcMap n := rfl

/-- The ordinary component of a negative is the component negative. -/
@[simp] lemma neg_hMap {D E : NatSBIDiagram (A := C)} (f : D ⟶ E) (n : ℕ) :
    (-f).hMap n = -f.hMap n := rfl

/-- The cyclic component of a negative is the component negative. -/
@[simp] lemma neg_hcMap {D E : NatSBIDiagram (A := C)} (f : D ⟶ E) (n : ℕ) :
    (-f).hcMap n = -f.hcMap n := rfl

/-- The ordinary component of a difference is the component difference. -/
@[simp] lemma sub_hMap {D E : NatSBIDiagram (A := C)} (f g : D ⟶ E) (n : ℕ) :
    (f - g).hMap n = f.hMap n - g.hMap n := rfl

/-- The cyclic component of a difference is the component difference. -/
@[simp] lemma sub_hcMap {D E : NatSBIDiagram (A := C)} (f g : D ⟶ E) (n : ℕ) :
    (f - g).hcMap n = f.hcMap n - g.hcMap n := rfl

/-- Natural scalars retain the ordinary component. -/
@[simp] lemma nsmul_hMap {D E : NatSBIDiagram (A := C)} (a : ℕ) (f : D ⟶ E) (n : ℕ) :
    (a • f).hMap n = a • f.hMap n := rfl

/-- Natural scalars retain the cyclic component. -/
@[simp] lemma nsmul_hcMap {D E : NatSBIDiagram (A := C)} (a : ℕ) (f : D ⟶ E) (n : ℕ) :
    (a • f).hcMap n = a • f.hcMap n := rfl

/-- Integer scalars retain the ordinary component. -/
@[simp] lemma zsmul_hMap {D E : NatSBIDiagram (A := C)} (a : ℤ) (f : D ⟶ E) (n : ℕ) :
    (a • f).hMap n = a • f.hMap n := rfl

/-- Integer scalars retain the cyclic component. -/
@[simp] lemma zsmul_hcMap {D E : NatSBIDiagram (A := C)} (a : ℤ) (f : D ⟶ E) (n : ℕ) :
    (a • f).hcMap n = a • f.hcMap n := rfl

/-- The two component families supply the additive group of SBI morphisms. -/
instance homAddCommGroup (D E : NatSBIDiagram (A := C)) : AddCommGroup (D ⟶ E) :=
  Function.Injective.addCommGroup (components D E) (components_injective D E)
    (by rfl) (by intro f g; rfl) (by intro f; rfl) (by intro f g; rfl)
    (by intro a f; rfl) (by intro a f; rfl)

/-- Composition is additive in the ordinary and cyclic component maps. -/
instance instPreadditive : Preadditive (NatSBIDiagram (A := C)) where
  comp_add := by
    intro D E K f g h
    apply hom_ext <;> intro n <;> simp only [comp_hMap, comp_hcMap, add_hMap,
      add_hcMap, comp_add]
  add_comp := by
    intro D E K f g h
    apply hom_ext <;> intro n <;> simp only [comp_hMap, comp_hcMap, add_hMap,
      add_hcMap, add_comp]

/-- Evaluation on ordinary homology is additive in every degree. -/
instance evalH_additive (n : ℕ) : (evalH (A := C) n).Additive where
  map_add := by intros; rfl

/-- Evaluation on cyclic homology is additive in every degree. -/
instance evalHC_additive (n : ℕ) : (evalHC (A := C) n).Additive where
  map_add := by intros; rfl

end CategoryTheory.NatSBIDiagram
