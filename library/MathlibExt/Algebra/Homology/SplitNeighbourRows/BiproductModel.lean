/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SplitNeighbourRows.Homotopy
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# Canonical split-neighbour complexes in an arbitrary shape

Boundary links and endpoint-zero objects give an actual three-summand complex. The
last source coordinate maps to the first target coordinate on each edge. Its two
canonical native split rows give the structural homology model.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v uD vD w

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits

/-- Boundary and structural homology objects with actual edge links and endpoint support. -/
structure NeighbourBiproductData (C : Type u) [Category.{v} C]
    {ι : Type w} (c : ComplexShape ι) where
  /-- The incoming boundary family. -/
  B : ι → C
  /-- The structural homology family. -/
  H : ι → C
  /-- The outgoing boundary family. -/
  D : ι → C
  /-- The original link on each actual edge of the shape. -/
  edgeIso : ∀ i j, c.Rel i j → D i ≅ B j
  /-- The incoming object is zero at a missing predecessor. -/
  incomingZero : ∀ i, ¬ c.Rel (c.prev i) i → IsZero (B i)
  /-- The outgoing object is zero at a missing successor. -/
  outgoingZero : ∀ i, ¬ c.Rel i (c.next i) → IsZero (D i)

namespace NeighbourBiproductData

variable {C : Type u} [Category.{v} C] {ι : Type w} {c : ComplexShape ι}
  (M : NeighbourBiproductData C c)

section Map

variable [HasZeroMorphisms C] {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]

/-- Zero-morphism coefficients map the boundary links and endpoint-zero support. -/
def map : NeighbourBiproductData D c where
  B i := F.obj (M.B i)
  H i := F.obj (M.H i)
  D i := F.obj (M.D i)
  edgeIso i j h := F.mapIso (M.edgeIso i j h)
  incomingZero i h := Functor.map_isZero F (M.incomingZero i h)
  outgoingZero i h := Functor.map_isZero F (M.outgoingZero i h)

/-- Identity coefficients retain the original boundary-link data. -/
@[simp]
lemma map_id : M.map (𝟭 C) = M := rfl

/-- Composed coefficients retain the original composition of boundary-link data. -/
lemma map_comp {E : Type*} [Category* E] [HasZeroMorphisms E]
    (G : D ⥤ E) [G.PreservesZeroMorphisms] :
    (M.map F).map G = M.map (F ⋙ G) := rfl

end Map

section Preadditive

variable [Preadditive C]
  [∀ i, HasBinaryBiproduct (M.B i) (M.H i)]
  [∀ i, HasBinaryBiproduct (M.B i ⊞ M.H i) (M.D i)]

/-- The actual term has incoming, structural homology and outgoing coordinates. -/
def term (i : ι) : C := (M.B i ⊞ M.H i) ⊞ M.D i

/-- The actual edge differential maps the last source coordinate to the first target coordinate. -/
def differential (i j : ι) : M.term i ⟶ M.term j := by
  classical
  exact if h : c.Rel i j then
    biprod.snd ≫ (M.edgeIso i j h).hom ≫ biprod.inl ≫ biprod.inl
  else 0

/-- Boundary links give an actual complex with its original coordinate differential. -/
def complex : HomologicalComplex C c where
  X := M.term
  d := M.differential
  shape i j h := by
    classical
    simp only [differential, dif_neg h]
  d_comp_d' i j k hij hjk := by
    classical
    simp only [differential, dif_pos hij, dif_pos hjk, Category.assoc,
      biprod.inl_snd_assoc, comp_zero, zero_comp]

/-- The two canonical binary biproduct splittings give actual native neighbour rows. -/
def rows : NeighbourSplitRows M.complex where
  B := M.B
  Z i := M.B i ⊞ M.H i
  H := M.H
  D := M.D
  b _ := biprod.inl
  p _ := biprod.snd
  z _ := biprod.inl
  q _ := biprod.snd
  bp _ := biprod.inl_snd
  zq _ := biprod.inl_snd
  boundarySplitting i := ShortComplex.Splitting.ofHasBinaryBiproduct (M.B i) (M.H i)
  termSplitting i := ShortComplex.Splitting.ofHasBinaryBiproduct
    (M.B i ⊞ M.H i) (M.D i)
  edgeIso := M.edgeIso
  differential i j h := by
    classical
    simp only [complex, differential, dif_pos h]
  incomingZero := M.incomingZero
  outgoingZero := M.outgoingZero

/-- The canonical projection is the original middle coordinate. -/
@[simp]
lemma rows_projection_f (i : ι) : M.rows.projection.f i = biprod.fst ≫ biprod.snd := rfl

/-- The canonical section is the original middle-coordinate inclusion. -/
@[simp]
lemma rows_section_f (i : ι) : M.rows.section.f i = biprod.inr ≫ biprod.inl := rfl

/-- The actual canonical complex has its earned native structural homology model. -/
def homotopyEquiv : HomotopyEquiv M.complex ((zeroDifferentialFunctor c).obj M.H) :=
  M.rows.homotopyEquiv

end Preadditive
end NeighbourBiproductData

namespace NeighbourSplitRows

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι} {K : HomologicalComplex C c}
  (R : NeighbourSplitRows K)

/-- The actual neighbour rows retain their boundary links and endpoint support as model data. -/
def biproductData : NeighbourBiproductData C c where
  B := R.B
  H := R.H
  D := R.D
  edgeIso := R.edgeIso
  incomingZero := R.incomingZero
  outgoingZero := R.outgoingZero

end NeighbourSplitRows
end HomologicalComplex
