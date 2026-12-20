/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.FirstQuadrantProductPrefix.Graded

/-!
# Original signed coordinates of the actual graded product column

The native row chart retains the original cell in total degree `p+q`.
After unop, its differential has the original first-coordinate sign.
Composing that chart with the earned graded-column isomorphism reads the
same signed differential of the actual categorical tail quotient.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory Limits Opposite

universe u v

namespace HomologicalComplex₂.FirstQuadrantProductPrefix

variable {C : Type u} [Category.{v} C] [Abelian C]
  (K : HomologicalComplex₂ Cᵒᵖ (ComplexShape.down ℕ) (ComplexShape.down ℕ))

/-- The native original-cell chart of a signed cochain column. -/
def columnXIso (p q n : ℕ) (h : p + q = n) :
    (column K p).X n ≅ unop ((K.X p).X q) :=
  (K.totalRowXIso p q n h).symm.unop

/-- The column chart reads the inverse of the original row chart after unop. -/
@[simp]
theorem columnXIso_hom (p q n : ℕ) (h : p + q = n) :
    (columnXIso K p q n h).hom = (K.totalRowXIso p q n h).inv.unop := rfl

/-- The inverse column chart retains the original row-chart hom. -/
@[simp]
theorem columnXIso_inv (p q n : ℕ) (h : p + q = n) :
    (columnXIso K p q n h).inv = (K.totalRowXIso p q n h).hom.unop := rfl

/-- The original column differential retains the native first-coordinate scalar sign. -/
@[reassoc]
theorem columnXIso_inv_d_hom (p q q' n n' : ℕ)
    (h : p + q = n) (h' : p + q' = n') :
    (columnXIso K p q n h).inv ≫ (column K p).d n n' ≫
        (columnXIso K p q' n' h').hom =
      ((ComplexShape.down ℕ).ε p • (K.X p).d q' q).unop := by
  have hc : (K.totalRowXIso p q' n' h').inv ≫ (K.totalRow p).d n' n ≫
      (K.totalRowXIso p q n h).hom = (ComplexShape.down ℕ).ε p • (K.X p).d q' q := by
    rw [← Category.assoc, K.totalRowXIso_inv_comp_d, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  simpa only [columnXIso_inv, columnXIso_hom, column,
    HomologicalComplex.unop_d, unop_comp, Category.assoc] using
    congrArg Quiver.Hom.unop hc

/-- The native signed differential at two adjacent original column degrees. -/
@[reassoc]
theorem columnXIso_inv_d_hom_succ (p q : ℕ) :
    (columnXIso K p q (p + q) rfl).inv ≫
        (column K p).d (p + q) (p + (q + 1)) ≫
        (columnXIso K p (q + 1) (p + (q + 1)) rfl).hom =
      ((ComplexShape.down ℕ).ε p • (K.X p).d (q + 1) q).unop :=
  columnXIso_inv_d_hom K p q (q + 1) (p + q) (p + (q + 1)) rfl rfl

/-- Column zero has the original unop differential without an additional sign. -/
@[reassoc]
theorem column_zero_differential (q : ℕ) :
    (columnXIso K 0 q q (Nat.zero_add q)).inv ≫
        (column K 0).d q (q + 1) ≫
        (columnXIso K 0 (q + 1) (q + 1) (Nat.zero_add (q + 1))).hom =
      ((K.X 0).d (q + 1) q).unop := by
  have hc := columnXIso_inv_d_hom K 0 q (q + 1) q (q + 1)
    (Nat.zero_add q) (Nat.zero_add (q + 1))
  have hε : (ComplexShape.down ℕ).ε 0 = (1 : ℤˣ) := rfl
  simpa only [hε, one_smul] using hc

/-- The first odd column retains the negative of the original differential. -/
@[reassoc]
theorem column_one_differential (q : ℕ) :
    (columnXIso K 1 q (1 + q) rfl).inv ≫
        (column K 1).d (1 + q) (1 + (q + 1)) ≫
        (columnXIso K 1 (q + 1) (1 + (q + 1)) rfl).hom =
      -((K.X 1).d (q + 1) q).unop := by
  have hc := columnXIso_inv_d_hom_succ K 1 q
  have hε : (ComplexShape.down ℕ).ε 1 = (-1 : ℤˣ) := rfl
  simpa only [hε, neg_one_smul, unop_neg] using hc

/-- The actual categorical graded quotient has the original new-column cell chart. -/
def gradedXIso (p q n : ℕ) (h : (p + 1) + q = n) :
    (graded K p).X n ≅ unop ((K.X (p + 1)).X q) :=
  (HomologicalComplex.eval C (ComplexShape.up ℕ) n).mapIso (gradedColumnIso K p) ≪≫
    columnXIso K (p + 1) q n h

/-- The actual graded chart factors through the earned signed-column comparison. -/
@[simp]
theorem gradedXIso_hom (p q n : ℕ) (h : (p + 1) + q = n) :
    (gradedXIso K p q n h).hom =
      (gradedColumnIso K p).hom.f n ≫ (columnXIso K (p + 1) q n h).hom := rfl

/-- The inverse graded chart is the original column inverse followed by the inverse comparison. -/
@[simp]
theorem gradedXIso_inv (p q n : ℕ) (h : (p + 1) + q = n) :
    (gradedXIso K p q n h).inv =
      (columnXIso K (p + 1) q n h).inv ≫ (gradedColumnIso K p).inv.f n := rfl

private theorem iso_inv_d_hom {A B : CochainComplex C ℕ} (e : A ≅ B) (n n' : ℕ) :
    e.inv.f n ≫ A.d n n' ≫ e.hom.f n' = B.d n n' := by
  rw [← Category.assoc, e.inv.comm, Category.assoc]
  have he := congrArg (fun f => f.f n') e.inv_hom_id
  simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f, Category.comp_id] using
    congrArg (fun f => B.d n n' ≫ f) he

/-- The actual graded quotient has exactly the original signed new-column differential. -/
@[reassoc]
theorem gradedXIso_inv_d_hom (p q q' n n' : ℕ)
    (h : (p + 1) + q = n) (h' : (p + 1) + q' = n') :
    (gradedXIso K p q n h).inv ≫ (graded K p).d n n' ≫
        (gradedXIso K p q' n' h').hom =
      ((ComplexShape.down ℕ).ε (p + 1) • (K.X (p + 1)).d q' q).unop := by
  calc
    _ = (columnXIso K (p + 1) q n h).inv ≫
        ((gradedColumnIso K p).inv.f n ≫ (graded K p).d n n' ≫
          (gradedColumnIso K p).hom.f n') ≫
        (columnXIso K (p + 1) q' n' h').hom := by
      simp only [gradedXIso_inv, gradedXIso_hom, Category.assoc]
    _ = (columnXIso K (p + 1) q n h).inv ≫
        (column K (p + 1)).d n n' ≫
        (columnXIso K (p + 1) q' n' h').hom := by
      rw [iso_inv_d_hom]
    _ = _ := columnXIso_inv_d_hom K (p + 1) q q' n n' h h'

/-- The first actual graded quotient has the negative original column-one differential. -/
@[reassoc]
theorem graded_zero_differential (q : ℕ) :
    (gradedXIso K 0 q (1 + q) rfl).inv ≫
        (graded K 0).d (1 + q) (1 + (q + 1)) ≫
        (gradedXIso K 0 (q + 1) (1 + (q + 1)) rfl).hom =
      -((K.X 1).d (q + 1) q).unop := by
  have hc := gradedXIso_inv_d_hom K 0 q (q + 1)
    (1 + q) (1 + (q + 1)) rfl rfl
  have hε : (ComplexShape.down ℕ).ε 1 = (-1 : ℤˣ) := rfl
  simpa only [hε, neg_one_smul, unop_neg] using hc

/-- The graded chart reads the actual tail inclusion into the next original product prefix. -/
@[reassoc]
theorem gradedπ_gradedXIso_inclusion (p q n : ℕ) (h : (p + 1) + q = n) :
    (gradedπ K p).f n ≫ (gradedXIso K p q n h).hom ≫
        (columnXIso K (p + 1) q n h).inv ≫ (columnInclusion K p).f n =
      (tailι K p).f n ≫ (projection K (p + 1)).f n := by
  have hc := congrArg (fun f => f.f n) (gradedColumnIso_original_projection K p)
  simpa only [gradedXIso_hom, Category.assoc, Iso.hom_inv_id_assoc,
    HomologicalComplex.comp_f] using hc

end HomologicalComplex₂.FirstQuadrantProductPrefix
