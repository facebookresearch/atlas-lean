/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence.Trace

/-!
# Insertion at the free coefficient

On the representable at the unique pair, move the first factor of the
coefficient past its second factor to become the first letter of the word.
Fill the vacated slot with the unit. This gives a section of the initial face
and commutes with the other faces after decreasing their index.
-/

@[expose] public noncomputable section

namespace MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence

open _root_.CategoryTheory MonoidalCategory HomologicalComplex CochainComplex.HomComplex
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGBarDiagonalModels
open MathlibExt.CategoryTheory.DGAlgebraCategoryModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.Algebra.Homology.DGCyclicBarModels
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

universe u

variable {k : Type u} [CommRing k] (A : DGAlgebra k)

variable {p q r i j n m : ℤ}

/-- The representable at the unique pair of algebra objects as a coefficient. -/
abbrev regular : Coeff A := freeModule k (point A)

/-- Put the unit before an algebra element in the free coefficient. -/
def unitPair : A.X ⟶ coeffValue A (regular A) :=
  (λ_ A.X).inv ≫ (MonObj.one (X := A.X) ⊗ₘ 𝟙 A.X)

private lemma unitPair_apply (v : A.X.X q) :
    ((unitPair A).f q).hom v =
      tensorElement A.X A.X (zero_add q) (dgId k (point A)) v := by
  rw [unitPair, comp_f, ModuleCat.hom_comp, LinearMap.comp_apply, empty_left, dgId_def]
  exact tensor_map (MonObj.one (X := A.X)) (𝟙 A.X) (zero_add q) (emptyWord k) v

/-- Insert the first coefficient factor in the word after interchanging the
coefficient factors and supplying a unit. -/
def insert (l : ℕ) : block A (regular A) l ⟶ block A (regular A) (l + 1) :=
  (((β_ A.X A.X).hom ≫ (unitPair A ⊗ₘ 𝟙 A.X)) ⊗ₘ 𝟙 (tensorPower A.X l)) ≫ (α_ _ _ _).hom

private lemma insert_apply (l : ℕ) (h : p + q = i) (e : i + r = n) (d : p + r = j)
    (u : A.X.X p) (v : A.X.X q) (w : (tensorPower A.X l).X r) :
    ((insert A l).f n).hom (tensorElement (coeffValue A (regular A)) _ e
      (tensorElement A.X A.X h u v) w) =
    (p * q).negOnePow • tensorElement (coeffValue A (regular A)) (tensorPower A.X (l + 1))
      (by omega : q + j = n) (((unitPair A).f q).hom v) (tensorElement A.X _ d u w) := by
  simp only [insert, comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  erw [tensor_map _ (𝟙 (tensorPower A.X l))]
  rw [comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  erw [tensor_braid h u v, map_zsmul_unit, tensor_map (unitPair A) (𝟙 A.X)]
  simp only [id_f, ModuleCat.hom_id, LinearMap.id_apply, tensor_sign, map_zsmul_unit]
  erw [tensor_assoc _ d e (((unitPair A).f q).hom v) u w]
  rfl

private lemma pair_right (u : A.X.X p) (v : A.X.X q) (a : A.X.X r)
    (h : p + q = i) (d : i + r = n) (e : p + r = j) :
    rightAct (point A) (regular A) (tensorElement A.X A.X h u v) a d =
      (q * r).negOnePow • tensorElement A.X A.X (by omega : j + q = n)
        (multiplyHomogeneous A u a e) v := by
  have w := free_right (point A) u v a h d e
  rw [point_comp A u a e] at w
  simp only [dgTensorHom_def] at w
  exact w

private lemma pair_left (a : A.X.X r) (u : A.X.X p) (v : A.X.X q)
    (h : p + q = i) (d : r + i = n) (e : r + q = j) :
    leftAct (point A) (regular A) a (tensorElement A.X A.X h u v) d =
      (r * p).negOnePow • tensorElement A.X A.X (by omega : p + j = n)
        u (multiplyHomogeneous A a v e) := by
  have w := free_left (point A) a u v h d e
  rw [point_comp A a v e] at w
  simp only [dgTensorHom_def] at w
  exact w

private lemma regular_ext (l : ℕ) {Y : Cochains k} {f g : block A (regular A) l ⟶ Y}
    (test : ∀ (p q r i n : ℤ) (h : p + q = i) (e : i + r = n)
      (u : A.X.X p) (v : A.X.X q) (w : (tensorPower A.X l).X r),
      (f.f n).hom (tensorElement (coeffValue A (regular A)) _ e
        (tensorElement A.X A.X h u v) w) =
      (g.f n).hom (tensorElement (coeffValue A (regular A)) _ e
        (tensorElement A.X A.X h u v) w)) : f = g := by
  refine HomologicalComplex.Hom.ext (funext fun n ↦ ?_)
  refine tensor_ext fun i r e z w ↦ ?_
  induction z using tensor_induction (K := A.X) (L := A.X) with
  | add x y hx hy =>
    have ha : tensorElement (coeffValue A (regular A)) _ e (x + y) w =
        tensorElement (coeffValue A (regular A)) _ e x w +
        tensorElement (coeffValue A (regular A)) _ e y w :=
      map_add ((pair (coeffValue A (regular A)) _ e).flip w) x y
    rw [ha, map_add, map_add, hx, hy]
  | pure p q h u v => exact test p q r i n h e u v w

private lemma unit_right (v : A.X.X q) (a : A.X.X p) (h : p + q = n) :
    rightAct (point A) (regular A) (((unitPair A).f q).hom v) a ((add_comm _ _).trans h) =
      (q * p).negOnePow • tensorElement A.X A.X h a v := by
  rw [unitPair_apply, pair_right A _ _ _ _ _ (zero_add p), ← point_comp, dgId_dgComp]

private lemma unit_left (a : A.X.X p) (v : A.X.X q) (h : p + q = n) :
    leftAct (point A) (regular A) a (((unitPair A).f q).hom v) h =
      ((unitPair A).f n).hom (multiplyHomogeneous A a v h) := by
  rw [unitPair_apply, unitPair_apply, pair_left A _ _ _ _ _ h, mul_zero, Int.negOnePow_zero,
    one_smul]

/-- Insertion is a section of the first face in every length. -/
lemma insert_initial (l : ℕ) :
    insert A l ≫ initial A (regular A) l = 𝟙 (block A (regular A) l) := by
  refine regular_ext A l fun p q r i n h e u v w ↦ ?_
  rw [comp_f, ModuleCat.hom_comp, LinearMap.comp_apply, insert_apply A l h e rfl,
    map_zsmul_unit]
  erw [initial_apply A (regular A) l ((add_comm q p).trans h) rfl _ _ u w]
  rw [unit_right, tensor_sign, smul_smul, mul_comm q p, Int.units_mul_self, one_smul]
  rfl

private lemma insert_product (l : ℕ) :
    insert A (l + 1) ≫ (𝟙 (coeffValue A (regular A)) ⊗ₘ internalFace A l 0) =
      initial A (regular A) l ≫ insert A l := by
  refine regular_ext A (l + 1) fun p q r i n h e u v w ↦ ?_
  induction w using tensor_induction (K := A.X) (L := tensorPower A.X l) with
  | add _ _ hx hy => rw [tensor_add, map_add, map_add, hx, hy]
  | pure s t d a y =>
    simp only [comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [insert_apply A (l + 1) h e rfl, map_zsmul_unit, tensor_map, id_f, ModuleCat.hom_id,
      LinearMap.id_apply]
    erw [head_apply A l rfl d rfl u a y,
      initial_apply A (regular A) l rfl d e (tensorElement A.X A.X h u v) a y]
    rw [pair_right A u v a h rfl rfl, tensor_sign, map_zsmul_unit, insert_apply A l _ _
      (by omega : p + s + t = p + r) _ v y, smul_smul, ← Int.negOnePow_add]
    congr 1
    rw [Int.negOnePow_eq_iff]
    exact ⟨-(q * s), by ring⟩

private lemma insert_internal (l : ℕ) (t : Fin (l + 1)) :
    insert A (l + 2) ≫ (𝟙 (coeffValue A (regular A)) ⊗ₘ internalFace A (l + 1) t.succ) =
      (𝟙 (coeffValue A (regular A)) ⊗ₘ internalFace A l t) ≫ insert A (l + 1) := by
  have h : internalFace A (l + 1) t.succ = 𝟙 A.X ⊗ₘ internalFace A l t := by
    simp only [internalFace, Fin.cases_succ]
  rw [h]
  simp only [insert, id_tensorHom, tensorHom_id, Category.assoc, ← associator_naturality_right,
    whisker_exchange_assoc]

private lemma insert_terminal (l : ℕ) :
    insert A (l + 1) ≫ terminalFace A (regular A) (l + 1) =
      terminalFace A (regular A) l ≫ insert A l := by
  refine regular_ext A (l + 1) fun p q r i n h e u v w ↦ ?_
  induction w using snoc_induction A l with
  | add _ _ hx hy => rw [tensor_add, map_add, map_add, hx, hy]
  | pure s t d y a =>
    simp only [comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [insert_apply A (l + 1) h e rfl, map_zsmul_unit,
      ← snoc_cons A.X l rfl (add_assoc p s t |>.trans (congrArg (p + ·) d)) d u y a,
      terminal_apply A (regular A) (l + 1) rfl, unit_left,
      terminal_apply A (regular A) l rfl, map_zsmul_unit, pair_left A a u v h rfl rfl,
      tensor_sign, map_zsmul_unit, insert_apply A l _ _ rfl u _ y]
    simp only [smul_smul, ← Int.negOnePow_add]
    congr 1
    subst i
    rw [Int.negOnePow_eq_iff]
    exact ⟨-(p * t), by ring⟩

private lemma insert_straight (l : ℕ) (t : Fin (l + 1)) :
    insert A (l + 1) ≫ straight A (regular A) (l + 1) t.succ =
      straight A (regular A) l t ≫ insert A l := by
  rw [straight_succ]
  induction t using Fin.cases with
  | zero => rw [straight_zero, insert_product]
  | succ u =>
    cases l with
    | zero => exact Fin.elim0 u
    | succ l => rw [straight_succ, insert_internal]

/-- After insertion, a face of positive index is the corresponding preceding
face followed by insertion, for a word originally of length `l + 1`. -/
lemma insert_face (l : ℕ) (t : Fin (l + 2)) :
    insert A (l + 1) ≫ face A (regular A) (l + 1) t.succ =
      face A (regular A) l t ≫ insert A l := by
  induction t using Fin.lastCases with
  | last => rw [Fin.succ_last, face_last, face_last, insert_terminal]
  | cast u => rw [← Fin.castSucc_succ, face_castSucc, face_castSucc, insert_straight]

open Preadditive

/-- The insertion contracts the horizontal differential at positive lengths. -/
lemma insert_boundary (l : ℕ) :
    insert A (l + 1) ≫ boundary A (regular A) (l + 1) +
      boundary A (regular A) l ≫ insert A l = 𝟙 _ := by
  have e : face A (regular A) (l + 1) 0 = initial A (regular A) (l + 1) :=
    (face_castSucc A (regular A) _ 0).trans (straight_zero A (regular A) _)
  rw [boundary, Fin.sum_univ_succ, boundary]
  simp only [Fin.val_zero, pow_zero, one_smul, e, comp_add, insert_initial, comp_sum, sum_comp,
    Fin.val_succ, pow_succ, mul_neg_one, neg_smul, comp_neg, comp_zsmul, insert_face,
    zsmul_comp, Finset.sum_neg_distrib, neg_add_cancel_right]

/-- Multiplication of the two free factors at length zero. -/
def augment : block A (regular A) 0 ⟶ A.X :=
  (ρ_ (A.X ⊗ A.X)).hom ≫ MonObj.mul

/-- The length-zero word with coefficient given by the unit and an algebra element. -/
def sectionZero : A.X ⟶ block A (regular A) 0 :=
  unitPair A ≫ (ρ_ (coeffValue A (regular A))).inv

/-- The section followed by augmentation is the identity by the left unit law. -/
lemma section_augment : sectionZero A ≫ augment A = 𝟙 A.X := by
  unfold sectionZero augment
  rw [Category.assoc]
  erw [Iso.inv_hom_id_assoc]
  unfold unitPair
  erw [Category.assoc, MonObj.one_mul, Iso.inv_hom_id]

private lemma insert_last_zero :
    insert A 0 ≫ terminalFace A (regular A) 0 = augment A ≫ sectionZero A := by
  apply (cancel_epi (show (A.X ⊗ A.X) ⟶ block A (regular A) 0 from (ρ_ (A.X ⊗ A.X)).inv)).mp
  unfold augment
  rw [Category.assoc]
  erw [Iso.inv_hom_id_assoc]
  refine HomologicalComplex.Hom.ext (funext fun n ↦ ?_)
  refine tensor_ext fun p q e u v ↦ ?_
  simp only [sectionZero, comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  erw [empty_right (tensorElement A.X A.X e u v),
    insert_apply A 0 e (add_zero n) (add_zero p) u v (emptyWord k)]
  rw [map_zsmul_unit, ← snoc_zero, terminal_apply A (regular A) 0 e, unit_left,
    add_zero, smul_smul, mul_comm q p, Int.units_mul_self, one_smul]
  exact (empty_right (K := coeffValue A (regular A))
    (((unitPair A).f n).hom (multiplyHomogeneous A u v e))).symm

/-- At length zero, the insertion identity has the extra augmentation term. -/
lemma insert_boundary_zero :
    insert A 0 ≫ boundary A (regular A) 0 + augment A ≫ sectionZero A = 𝟙 _ := by
  have e : face A (regular A) 0 0 = initial A (regular A) 0 :=
    (face_castSucc A (regular A) _ 0).trans (straight_zero A (regular A) _)
  have d : face A (regular A) 0 1 = terminalFace A (regular A) 0 :=
    face_last A (regular A) 0
  rw [boundary, Fin.sum_univ_two, e, d]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, one_smul, pow_one, neg_smul, comp_add,
    comp_neg, insert_initial, insert_last_zero, neg_add_cancel_right]

end MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence
