/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.FirstQuadrantProductPrefix.Basic
public import MathlibExt.Algebra.Homology.FirstQuadrantGradedPiece

/-!
# Original coordinates of product prefixes

Every retained coordinate is the unop of the original partial-total cell
inclusion. The prefix projection and its bicomplex naturality therefore
read the original cells without a chosen replacement. The chosen product
chart uses the actual stupid-truncated diagonal; its omitted columns are
zero objects.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory Limits Opposite

universe u v

namespace HomologicalComplex₂.FirstQuadrantProductPrefix

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasFiniteProducts C]
  (K : HomologicalComplex₂ Cᵒᵖ (ComplexShape.down ℕ) (ComplexShape.down ℕ))

/-- The original cell projection of the full product total. -/
def totalCoordinate (i j n : ℕ) (h : i + j = n) :
    ((K.total (ComplexShape.down ℕ)).unop).X n ⟶ unop ((K.X i).X j) :=
  (K.ιTotal (ComplexShape.down ℕ) i j n h).unop

/-- The retained original cell projection of a product prefix. -/
def coordinate (p : ℕ) (i : Fin (p + 1)) (j n : ℕ) (h : i.1 + j = n) :
    (stage K p).X n ⟶ unop ((K.X i.1).X j) :=
  (K.partialTotalComponent p i j n h).unop

/-- Projecting to a prefix and then to a retained cell is the original total coordinate. -/
@[reassoc (attr := simp)]
theorem projection_coordinate (p : ℕ) (i : Fin (p + 1)) (j n : ℕ)
    (h : i.1 + j = n) :
    (projection K p).f n ≫ coordinate K p i j n h =
      totalCoordinate K i.1 j n h := by
  simpa only [projection_f, coordinate, totalCoordinate, ← unop_comp] using
    congrArg Quiver.Hom.unop (K.partialTotalComponent_comp_partialTotalι p i j n h)

/-- Changing a cut preserves every retained original coordinate. -/
@[reassoc (attr := simp)]
theorem transition_coordinate {p q : ℕ} (hpq : p ≤ q) (i : Fin (p + 1))
    (j n : ℕ) (h : i.1 + j = n) :
    (transition K hpq).f n ≫ coordinate K p i j n h =
      coordinate K q ⟨i.1, by omega⟩ j n h := by
  simpa only [transition_f, coordinate, ← unop_comp] using
    congrArg Quiver.Hom.unop (K.partialTotalComponent_partialTotalMap hpq i j n h)

/-- Original total coordinates jointly detect maps into the product total. -/
theorem total_hom_ext (n : ℕ) {A : C}
    {f g : A ⟶ ((K.total (ComplexShape.down ℕ)).unop).X n}
    (h : ∀ (i j : ℕ) (hij : i + j = n),
      f ≫ totalCoordinate K i j n hij = g ≫ totalCoordinate K i j n hij) : f = g := by
  apply Quiver.Hom.op_inj
  apply HomologicalComplex₂.total.hom_ext
  intro i j hij
  simpa only [totalCoordinate, ← op_comp, Quiver.Hom.op_unop] using
    congrArg Quiver.Hom.op (h i j hij)

/-- Retained coordinates jointly detect maps into a product prefix. -/
theorem stage_hom_ext (p n : ℕ) {A : C} {f g : A ⟶ (stage K p).X n}
    (h : ∀ (i : Fin (p + 1)) (j : ℕ) (hij : i.1 + j = n),
      f ≫ coordinate K p i j n hij = g ≫ coordinate K p i j n hij) : f = g := by
  apply Quiver.Hom.op_inj
  apply horizontalFilteredTotal_hom_ext K p n
  intro x
  simpa only [horizontalFilteredTotalι, coordinate, ← op_comp,
    Quiver.Hom.op_unop] using
    congrArg Quiver.Hom.op
      (h ⟨x.val.val.1, Nat.lt_succ_of_le x.property⟩ x.val.val.2 x.val.property)

/-- Maps into a prefix complex are detected by all original retained coordinates. -/
theorem complex_hom_ext (p : ℕ) {A : CochainComplex C ℕ}
    {f g : A ⟶ stage K p}
    (h : ∀ (n : ℕ) (i : Fin (p + 1)) (j : ℕ) (hij : i.1 + j = n),
      f.f n ≫ coordinate K p i j n hij = g.f n ≫ coordinate K p i j n hij) : f = g := by
  ext n
  exact stage_hom_ext K p n (h n)

/-- The actual stupid-truncated diagonal family of a prefix degree. -/
def productFamily (p n : ℕ) (x : DownNatTotalFiber n) : C :=
  unop (((K.firstStupidTrunc p).X x.val.1).X x.val.2)

/-- The chosen coproduct in the opposite category is the chosen product of the actual cells. -/
def productIso (p n : ℕ) : (stage K p).X n ≅ ∏ᶜ (productFamily K p n) :=
  (opProductIsoCoproduct (productFamily K p n)).unop

/-- The product chart reads the native injection of the actual truncated diagonal cell. -/
@[reassoc]
theorem productIso_hom_π (p n : ℕ) (x : DownNatTotalFiber n) :
    (productIso K p n).hom ≫ Pi.π (productFamily K p n) x =
      ((K.firstStupidTrunc p).ιTotal (ComplexShape.down ℕ)
        x.val.1 x.val.2 n x.property).unop := by
  simpa only [productIso, productFamily, ← unop_comp] using
    congrArg Quiver.Hom.unop
      (π_comp_opProductIsoCoproduct_hom (productFamily K p n) x)

/-- The native product chart is an isomorphism, independently of finite-limit preservation. -/
instance productIso_hom_isIso (p n : ℕ) : IsIso (productIso K p n).hom := inferInstance

variable {K}
  {L : HomologicalComplex₂ Cᵒᵖ (ComplexShape.down ℕ) (ComplexShape.down ℕ)}

/-- Prefix maps retain the actual map of every bicomplex cell. -/
@[reassoc]
theorem map_coordinate (φ : K ⟶ L) (p : ℕ) (i : Fin (p + 1)) (j n : ℕ)
    (h : i.1 + j = n) :
    (map φ p).f n ≫ coordinate K p i j n h =
      coordinate L p i j n h ≫ ((φ.f i.1).f j).unop := by
  simpa only [map_f, coordinate, ← unop_comp] using
    congrArg Quiver.Hom.unop (K.partialTotalComponent_naturality φ p i j n h)

/-- The original total map reads the original cell map. -/
@[reassoc]
theorem totalMap_coordinate (φ : K ⟶ L) (i j n : ℕ) (h : i + j = n) :
    (totalMap φ).f n ≫ totalCoordinate K i j n h =
      totalCoordinate L i j n h ≫ ((φ.f i).f j).unop := by
  simpa only [totalMap, HomologicalComplex.unopFunctor_map_f, totalCoordinate,
    ← unop_comp] using
    congrArg Quiver.Hom.unop
      (HomologicalComplex₂.ιTotal_map φ (ComplexShape.down ℕ) i j n h)

end HomologicalComplex₂.FirstQuadrantProductPrefix
