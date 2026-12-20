/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PartialTotalFunctor
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
public meta import Lean.Elab.Tactic.Omega

/-!
# Inverse product prefixes of a first-quadrant total

The partial totals of the original bicomplex in the opposite category
already have canonical inclusions and transitions. Applying the native
unop functor gives an inverse diagram of product prefixes. Its projections
come from those same inclusions; no new totalization or differential is
chosen.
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

local notation "U" => HomologicalComplex.unopFunctor C (ComplexShape.down ℕ)

variable (K : HomologicalComplex₂ Cᵒᵖ (ComplexShape.down ℕ) (ComplexShape.down ℕ))

/-- The product prefix retaining the first-coordinate degrees through `p`.
It is the native unop of the original partial total. -/
abbrev stage (p : ℕ) : CochainComplex C ℕ := (K.partialTotal p).unop

/-- The original partial-total inclusion, read as a product-prefix projection. -/
def projection (p : ℕ) : (K.total (ComplexShape.down ℕ)).unop ⟶ stage K p :=
  U.map (K.partialTotalι p).op

/-- Forgetting the additional columns between two cuts. -/
def transition {p q : ℕ} (h : p ≤ q) : stage K q ⟶ stage K p :=
  U.map (K.partialTotalMap h).op

/-- Prefix projections are literally the original inclusion components after unop. -/
@[simp]
theorem projection_f (p n : ℕ) :
    (projection K p).f n = ((K.partialTotalι p).f n).unop := rfl

/-- A prefix transition is the original partial-total map after unop. -/
@[simp]
theorem transition_f {p q : ℕ} (h : p ≤ q) (n : ℕ) :
    (transition K h).f n = ((K.partialTotalMap h).f n).unop := rfl

/-- The cochain differential of a prefix retains the original signed total differential. -/
@[simp]
theorem stage_d (p n m : ℕ) :
    (stage K p).d n m = ((K.partialTotal p).d m n).unop := rfl

/-- Taking a smaller prefix after taking a larger prefix gives the original projection. -/
@[reassoc (attr := simp)]
theorem projection_transition {p q : ℕ} (h : p ≤ q) :
    projection K q ≫ transition K h = projection K p := by
  change U.map (K.partialTotalι q).op ≫ U.map (K.partialTotalMap h).op = _
  rw [← Functor.map_comp, ← op_comp, K.partialTotalMap_comp_partialTotalι]
  rfl

/-- Forgetting no columns is the identity. -/
@[simp]
theorem transition_refl (p : ℕ) : transition K (le_refl p) = 𝟙 (stage K p) := by
  change U.map (K.partialTotalMap (le_refl p)).op = _
  rw [K.partialTotalMap_refl, op_id, Functor.map_id]

/-- Two successive cuts compose to the direct cut. -/
@[reassoc (attr := simp)]
theorem transition_comp {p q r : ℕ} (h : p ≤ q) (h' : q ≤ r) :
    transition K h' ≫ transition K h = transition K (h.trans h') := by
  change U.map (K.partialTotalMap h').op ≫ U.map (K.partialTotalMap h).op = _
  rw [← Functor.map_comp, ← op_comp, K.partialTotalMap_comp]
  rfl

/-- The existing partial-total diagram, transported through the native unop equivalence. -/
def diagram : ℕᵒᵖ ⥤ CochainComplex C ℕ := K.partialTotalFunctor.op ⋙ U

/-- The object at a cut is the actual product prefix. -/
@[simp]
theorem diagram_obj (p : ℕ) : (diagram K).obj (op p) = stage K p := rfl

/-- The map of the inverse diagram is the actual prefix transition. -/
@[simp]
theorem diagram_map {p q : ℕ} (h : p ≤ q) :
    (diagram K).map (homOfLE h).op = transition K h := rfl

/-- The original total projects compatibly to every prefix. -/
def projections : (Functor.const ℕᵒᵖ).obj (K.total (ComplexShape.down ℕ)).unop ⟶
    diagram K where
  app p := projection K p.unop
  naturality {p q} f := by
    change 𝟙 _ ≫ projection K q.unop =
      projection K p.unop ≫ transition K (leOfHom f.unop)
    rw [projection_transition, Category.id_comp]

/-- The compatible cone has the original total as its vertex. -/
def cone : Cone (diagram K) where
  pt := (K.total (ComplexShape.down ℕ)).unop
  π := projections K

/-- Every projection is an epimorphism, since the original partial-total inclusion is monic. -/
instance projection_epi (p : ℕ) : Epi (projection K p) := by
  change Epi (U.map (K.partialTotalι p).op)
  infer_instance

/-- Every prefix transition is an epimorphism. -/
instance transition_epi {p q : ℕ} (h : p ≤ q) : Epi (transition K h) := by
  change Epi (U.map (K.partialTotalMap h).op)
  infer_instance

variable {K}
  {L N : HomologicalComplex₂ Cᵒᵖ (ComplexShape.down ℕ) (ComplexShape.down ℕ)}

/-- An original bicomplex map induces a contravariant map of actual product prefixes. -/
def map (φ : K ⟶ L) (p : ℕ) : stage L p ⟶ stage K p :=
  U.map (K.partialTotalHom φ p).op

/-- The contravariant map of the original native totals. -/
def totalMap (φ : K ⟶ L) : (L.total (ComplexShape.down ℕ)).unop ⟶
    (K.total (ComplexShape.down ℕ)).unop :=
  U.map (HomologicalComplex₂.total.map φ (ComplexShape.down ℕ)).op

/-- The prefix map retains the original component of the partial-total map. -/
@[simp]
theorem map_f (φ : K ⟶ L) (p n : ℕ) :
    (map φ p).f n = ((K.partialTotalHom φ p).f n).unop := rfl

/-- The original bicomplex map commutes with every product-prefix projection. -/
@[reassoc]
theorem projection_naturality (φ : K ⟶ L) (p : ℕ) :
    totalMap φ ≫ projection K p = projection L p ≫ map φ p := by
  change U.map (HomologicalComplex₂.total.map φ (ComplexShape.down ℕ)).op ≫
    U.map (K.partialTotalι p).op = U.map (L.partialTotalι p).op ≫
      U.map (K.partialTotalHom φ p).op
  simp only [← Functor.map_comp, ← op_comp]
  rw [K.partialTotalHom_ι_naturality]

/-- Bicomplex maps commute with changing a prefix cut. -/
@[reassoc]
theorem transition_naturality (φ : K ⟶ L) {p q : ℕ} (h : p ≤ q) :
    map φ q ≫ transition K h = transition L h ≫ map φ p := by
  change U.map (K.partialTotalHom φ q).op ≫ U.map (K.partialTotalMap h).op =
    U.map (L.partialTotalMap h).op ≫ U.map (K.partialTotalHom φ p).op
  simp only [← Functor.map_comp, ← op_comp]
  rw [K.partialTotalMap_naturality]

/-- Identity bicomplex maps induce identity prefix maps. -/
@[simp]
theorem map_id (p : ℕ) : map (𝟙 K) p = 𝟙 (stage K p) := by
  change U.map (K.partialTotalHom (𝟙 K) p).op = _
  rw [K.partialTotalHom_id, op_id, Functor.map_id]

/-- Composition of bicomplex maps reverses the order of prefix maps. -/
@[simp]
theorem map_comp (φ : K ⟶ L) (ψ : L ⟶ N) (p : ℕ) :
    map (φ ≫ ψ) p = map ψ p ≫ map φ p := by
  change U.map (K.partialTotalHom (φ ≫ ψ) p).op = _
  rw [K.partialTotalHom_comp, op_comp, Functor.map_comp]

/-- The contravariant maps assemble into a map of inverse prefix diagrams. -/
def diagramMap (φ : K ⟶ L) : diagram L ⟶ diagram K where
  app p := map φ p.unop
  naturality {p q} f := by
    change transition L (leOfHom f.unop) ≫ map φ q.unop =
      map φ p.unop ≫ transition K (leOfHom f.unop)
    exact (transition_naturality φ (leOfHom f.unop)).symm

/-- The bicomplex-variable functor at one fixed product-prefix cut. -/
def stageFunctor (p : ℕ) :
    (HomologicalComplex₂ Cᵒᵖ (ComplexShape.down ℕ) (ComplexShape.down ℕ))ᵒᵖ ⥤
      CochainComplex C ℕ :=
  (partialTotalStageFunctor (C := Cᵒᵖ) p).op ⋙ U

/-- The stage functor acts by the original partial total after unop. -/
@[simp]
theorem stageFunctor_obj (p : ℕ) :
    (stageFunctor (C := C) p).obj (op K) = stage K p := rfl

/-- The stage functor acts on original bicomplex maps by the computed prefix map. -/
@[simp]
theorem stageFunctor_map (φ : K ⟶ L) (p : ℕ) :
    (stageFunctor (C := C) p).map φ.op = map φ p := rfl

end HomologicalComplex₂.FirstQuadrantProductPrefix
