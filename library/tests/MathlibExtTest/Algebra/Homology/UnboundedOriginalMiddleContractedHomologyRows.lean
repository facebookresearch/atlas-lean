/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.Models.WeakMiddleHomotopyClassLifts
public import MathlibExtTest.Algebra.Homology.UnboundedNativeNilpotentModelMapTests
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Actual unbounded middle-contracted integer and coefficient homology rows

The original integral operators P = E12 and Q = E21 satisfy QP + PQ = 1.
Their actual retained cochain maps therefore contract the middle of the P/P row.
On the original four-coordinate full complex, the same sum is the retained
projector, with its explicit original chain homotopy to the identity.

Arbitrary additive coefficients give exact native homology rows at every integer
degree. This is local exactness from the actual middle homotopy, not exactness of
the coefficient functor. The native supplied model sequence Iso retains the
original full/retained projection and inclusion maps.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace MathlibExtTest.UnboundedSplitContractingIntegerBlock

open CategoryTheory CategoryTheory.Category HomologicalComplex

/-- The two original integral nilpotent operators contract their middle
module: QP + PQ is the actual two-coordinate identity. The coordinate equation
does not supply inverse or commuting operator data and holds before homology. -/
theorem coordinate_middle_contraction :
    lowerOperator ≫ upperOperator + upperOperator ≫ lowerOperator = 𝟙 retainedModule := by
  ext x <;> simp [lowerOperator, upperOperator]

private theorem retained_operator_zero :
    retainedOperatorMap (0 : retainedModule ⟶ retainedModule) = 0 := by
  apply HomologicalComplex.hom_ext
  intro i
  rfl

private theorem retained_operator_id : retainedOperatorMap (𝟙 retainedModule) = 𝟙 retainedComplex := by
  apply HomologicalComplex.hom_ext
  intro i
  rfl

private theorem full_operator_add (a b : retainedModule ⟶ retainedModule) :
    fullOperatorMap (a + b) = fullOperatorMap a + fullOperatorMap b := by
  apply HomologicalComplex.hom_ext
  intro i
  change projection ≫ (a + b) ≫ inclusion =
    projection ≫ a ≫ inclusion + projection ≫ b ≫ inclusion
  simp only [Preadditive.comp_add, Preadditive.add_comp]

/-- The actual P/P retained row is a native short complex of unbounded
integer complexes. Its zero composite is the original square-zero cochain
operator law, not a generic zero row or a desired homology-exactness premise. -/
def retainedUpperRow : ShortComplex (CochainComplex V ℤ) :=
  ShortComplex.mk (retainedOperatorMap upperOperator) (retainedOperatorMap upperOperator)
    (by rw [← retainedOperatorMap_comp, coordinate_square_zero.1, retained_operator_zero])

/-- The actual full P/P row uses the two original four-coordinate cochain
operators. Their original square-zero identity makes the native short complex,
with every original full degree object retained. -/
def fullUpperRow : ShortComplex (CochainComplex V ℤ) :=
  ShortComplex.mk (fullOperatorMap upperOperator) (fullOperatorMap upperOperator)
    upper_full_cochain_squared

/-- The original retained reverse cochain maps contract the middle of its
P/P row. This is the actual constant-cochain image of QP + PQ = 1, before any
coefficient functor or homology object is introduced. -/
theorem retained_row_middle_identity :
    retainedOperatorMap lowerOperator ≫ retainedUpperRow.f +
      retainedUpperRow.g ≫ retainedOperatorMap lowerOperator = 𝟙 retainedComplex := by
  apply HomologicalComplex.hom_ext
  intro i
  change lowerOperator ≫ upperOperator + upperOperator ≫ lowerOperator = 𝟙 retainedModule
  exact coordinate_middle_contraction

/-- The original full reverse/row composites sum to the actual retained
projector. The concrete retained section cancels between cochain operators,
so the contracting integer coordinate pair remains part of the full complex. -/
theorem full_row_middle_projector :
    fullOperatorMap lowerOperator ≫ fullUpperRow.f +
      fullUpperRow.g ≫ fullOperatorMap lowerOperator = projectionMap ≫ inclusionMap := by
  change fullOperatorMap lowerOperator ≫ fullOperatorMap upperOperator +
    fullOperatorMap upperOperator ≫ fullOperatorMap lowerOperator = projectionMap ≫ inclusionMap
  rw [← fullOperatorMap_comp, ← fullOperatorMap_comp, ← full_operator_add,
    coordinate_middle_contraction]
  simp only [fullOperatorMap, retained_operator_id, Category.id_comp]

/-- The actual full P/P row is middle-contracted up to its original chain
homotopy. The native negative reverse homotopy of the retained projector is
used directly; exact homology or an expected model comparison is not assumed. -/
def fullRowMiddleHomotopy :
    Homotopy (fullOperatorMap lowerOperator ≫ fullUpperRow.f +
      fullUpperRow.g ≫ fullOperatorMap lowerOperator) (𝟙 fullComplex) := by
  rw [full_row_middle_projector]
  exact retainedProjectorHomotopy

/-- Every actual full cochain operator commutes with the original retained
projection in its stated source order. The concrete inclusion/projection
section proves this equation, without a supplied homology source square. -/
theorem original_projection_operator_square (a : retainedModule ⟶ retainedModule) :
    projectionMap ≫ retainedOperatorMap a = fullOperatorMap a ≫ projectionMap := by
  simp only [fullOperatorMap, Category.assoc, inclusionMap_projectionMap_assoc, Category.id_comp]

/-- The original P/P row projection square is an actual native chain
homotopy from equality. This supplies the original source compatibility for
the retained homotopy-model sequence, rather than its desired homology square. -/
def fullRetainedUpperRowHomotopy :
    Homotopy (actualRetainedModel.hom ≫ retainedUpperRow.f)
      (fullUpperRow.f ≫ actualRetainedModel.hom) :=
  Homotopy.ofEq (original_projection_operator_square upperOperator)

section Coefficient

variable {D : Type*} [Category* D] [Abelian D] (H : V ⥤ D) [H.Additive] (i : ℤ)

/-- Any additive coefficient gives an exact native homology row of the
original full P/P sequence, at every integer degree. The original middle
chain homotopy earns its actual homology contraction; the coefficient need
not preserve arbitrary exact sequences or original homology. -/
theorem full_upper_image_homology_exact :
    (fullUpperRow.map (H.mapHomologicalComplex (.up ℤ) ⋙ homologyFunctor D (.up ℤ) i)).Exact :=
  NativeHomotopyModels.image_homology_exact_of_weak_middle fullUpperRow
    (fullOperatorMap lowerOperator) (fullOperatorMap lowerOperator) fullRowMiddleHomotopy H i

/-- The actual retained P/P coefficient-homology row is exact by its original
middle identity. Native homology maps the equality homotopy, so neither an
exact coefficient nor an asserted retained homology model is supplied. -/
theorem retained_upper_image_homology_exact :
    (retainedUpperRow.map (H.mapHomologicalComplex (.up ℤ) ⋙ homologyFunctor D (.up ℤ) i)).Exact :=
  NativeHomotopyModels.image_homology_exact_of_weak_middle retainedUpperRow
    (retainedOperatorMap lowerOperator) (retainedOperatorMap lowerOperator)
    (Homotopy.ofEq retained_row_middle_identity) H i

/-- The original full/retained projection and inclusion give the actual
native model homology-sequence Iso of the P/P rows. All three original model
maps and both original source homotopies are retained, after an arbitrary
additive coefficient and in every unbounded integer degree. -/
def fullRetainedUpperHomologyIso :
    fullUpperRow.map (H.mapHomologicalComplex (.up ℤ) ⋙ homologyFunctor D (.up ℤ) i) ≅
      retainedUpperRow.map (H.mapHomologicalComplex (.up ℤ) ⋙ homologyFunctor D (.up ℤ) i) :=
  NativeHomotopyModels.imageHomologySequenceModelIso fullUpperRow retainedUpperRow
    actualRetainedModel actualRetainedModel actualRetainedModel
    fullRetainedUpperRowHomotopy fullRetainedUpperRowHomotopy H i

/-- The middle native row comparison is the homology map of the original
full-model projection after coefficients. This characteristic keeps the actual
cochain producer, without a separate faithful or expected homology reader. -/
theorem fullRetainedUpperHomologyIso_hom_middle :
    (fullRetainedUpperHomologyIso H i).hom.τ₂ =
      homologyMap ((H.mapHomologicalComplex (.up ℤ)).map projectionMap) i := rfl

/-- The inverse middle comparison is the original retained inclusion in
coefficient-image homology. It is the native inverse earned from the actual
original model homotopy, with no coefficient exactness or inverse-square input. -/
theorem fullRetainedUpperHomologyIso_inv_middle :
    (fullRetainedUpperHomologyIso H i).inv.τ₂ =
      homologyMap ((H.mapHomologicalComplex (.up ℤ)).map inclusionMap) i := rfl

end Coefficient

end MathlibExtTest.UnboundedSplitContractingIntegerBlock
