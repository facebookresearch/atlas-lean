/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.FirstQuadrantProductPrefix.ColumnCoordinates

/-!
# Homology charts of actual graded product columns

The associated graded is the actual categorical quotient of the kernel
tails. Its earned cochain isomorphism with the original signed column
therefore gives a native homology isomorphism. Its cycle-projection
characteristics retain the actual quotient map and original homology
classes. This chart concerns homology of the graded complex; associated
graded total homology requires its separate spectral-sequence comparison.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory Limits Opposite HomologicalComplex

universe u v

namespace HomologicalComplex₂.FirstQuadrantProductPrefix

variable {C : Type u} [Category.{v} C] [Abelian C]
  (K : HomologicalComplex₂ Cᵒᵖ (ComplexShape.down ℕ) (ComplexShape.down ℕ))

/-- The earned native homology chart of the actual categorical graded quotient. -/
def gradedHomologyIso (p n : ℕ) :
    (graded K p).homology n ≅ (column K (p + 1)).homology n :=
  homologyMapIso (gradedColumnIso K p) n

/-- The homology chart is the actual homology image of the cochain comparison. -/
@[simp]
theorem gradedHomologyIso_hom (p n : ℕ) :
    (gradedHomologyIso K p n).hom = homologyMap (gradedColumnIso K p).hom n := rfl

/-- The inverse homology chart is the actual homology image of the inverse comparison. -/
@[simp]
theorem gradedHomologyIso_inv (p n : ℕ) :
    (gradedHomologyIso K p n).inv = homologyMap (gradedColumnIso K p).inv n := rfl

/-- The actual quotient map followed by its homology chart is the original column class map. -/
@[reassoc (attr := simp)]
theorem homologyMap_gradedπ_chart (p n : ℕ) :
    homologyMap (gradedπ K p) n ≫ (gradedHomologyIso K p n).hom =
      homologyMap (tailToColumn K p) n := by
  rw [gradedHomologyIso_hom, ← homologyMap_comp, gradedπ_gradedColumnIso]

/-- The actual column class map followed by the inverse chart is the native graded quotient map. -/
@[reassoc]
theorem homologyMap_tailToColumn_inverse (p n : ℕ) :
    homologyMap (tailToColumn K p) n ≫ (gradedHomologyIso K p n).inv =
      homologyMap (gradedπ K p) n := by
  rw [← homologyMap_gradedπ_chart, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- The earned homology chart retains the native projection of actual graded cycles. -/
@[reassoc]
theorem gradedHomologyIso_cycles_character (p n : ℕ) :
    (graded K p).homologyπ n ≫ (gradedHomologyIso K p n).hom =
      cyclesMap (gradedColumnIso K p).hom n ≫ (column K (p + 1)).homologyπ n :=
  homologyπ_naturality (gradedColumnIso K p).hom n

/-- The quotient-cycle characteristic reads the original column class map. -/
@[reassoc]
theorem gradedπ_cycles_character (p n : ℕ) :
    cyclesMap (gradedπ K p) n ≫ (graded K p).homologyπ n ≫
        (gradedHomologyIso K p n).hom =
      (tail K p).homologyπ n ≫ homologyMap (tailToColumn K p) n := by
  rw [← Category.assoc, ← homologyπ_naturality, Category.assoc,
    homologyMap_gradedπ_chart]

/-- The actual graded homology is read in the original opposite-category signed row. -/
def gradedOriginalHomologyIso (p n : ℕ) :
    (graded K p).homology n ≅ unop ((K.totalRow (p + 1)).homology n) :=
  gradedHomologyIso K p n ≪≫ HomologicalComplex.homologyUnop (K.totalRow (p + 1)) n

/-- The original-row homology chart retains both actual native comparison maps. -/
@[simp]
theorem gradedOriginalHomologyIso_hom (p n : ℕ) :
    (gradedOriginalHomologyIso K p n).hom =
      (gradedHomologyIso K p n).hom ≫
        (HomologicalComplex.homologyUnop (K.totalRow (p + 1)) n).hom := rfl

/-- The actual quotient-class map has its specified original-row homology readout. -/
@[reassoc]
theorem gradedπ_original_homology_character (p n : ℕ) :
    homologyMap (gradedπ K p) n ≫ (gradedOriginalHomologyIso K p n).hom =
      homologyMap (tailToColumn K p) n ≫
        (HomologicalComplex.homologyUnop (K.totalRow (p + 1)) n).hom := by
  rw [gradedOriginalHomologyIso_hom, ← Category.assoc, homologyMap_gradedπ_chart]

variable {K}
  {L : HomologicalComplex₂ Cᵒᵖ (ComplexShape.down ℕ) (ComplexShape.down ℕ)}

/-- The earned native graded-homology chart is natural for the original bicomplex map. -/
@[reassoc]
theorem gradedHomologyIso_naturality (φ : K ⟶ L) (p n : ℕ) :
    homologyMap (gradedHom φ p) n ≫ (gradedHomologyIso K p n).hom =
      (gradedHomologyIso L p n).hom ≫ homologyMap (columnMap φ (p + 1)) n := by
  simp only [gradedHomologyIso_hom, ← homologyMap_comp]
  rw [gradedColumnIso_naturality]

/-- The inverse chart retains the same original graded and column maps. -/
@[reassoc]
theorem gradedHomologyIso_inv_naturality (φ : K ⟶ L) (p n : ℕ) :
    homologyMap (columnMap φ (p + 1)) n ≫ (gradedHomologyIso K p n).inv =
      (gradedHomologyIso L p n).inv ≫ homologyMap (gradedHom φ p) n := by
  apply (cancel_epi (gradedHomologyIso L p n).hom).1
  rw [← Category.assoc, ← gradedHomologyIso_naturality, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

/-- The original quotient-class map is natural in the native homology of actual tails. -/
@[reassoc]
theorem tailToColumn_homology_naturality (φ : K ⟶ L) (p n : ℕ) :
    homologyMap (tailHom φ p) n ≫ homologyMap (tailToColumn K p) n =
      homologyMap (tailToColumn L p) n ≫ homologyMap (columnMap φ (p + 1)) n := by
  simp only [← homologyMap_comp]
  rw [tailToColumn_naturality]

end HomologicalComplex₂.FirstQuadrantProductPrefix
