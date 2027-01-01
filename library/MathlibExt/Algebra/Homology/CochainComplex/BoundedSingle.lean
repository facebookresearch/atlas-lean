/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.Algebra.Homology.Single
public import MathlibExt.Algebra.Homology.CochainComplex.Bounded

/-!
# The original single complex in the original bounded category

Every integer single complex is bounded, so the stock single-complex functor
lifts to the full subcategory of bounded complexes. The lift retains every
original object and map, so Mathlib's lemmas on `HomologicalComplex.single`
describe its terms, its component maps and its evaluation.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

universe uE vE

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex

variable (E : Type uE) [Category.{vE} E] [HasZeroMorphisms E] [HasZeroObject E]

/-- The original integer single complex is bounded. -/
theorem bounded_single (j : ℤ) (X : E) :
    CochainComplex.bounded E ((HomologicalComplex.single E (.up ℤ) j).obj X) := by
  refine (CochainComplex.bounded_iff E _).2 ⟨j, j, ?_⟩
  intro i hi
  exact HomologicalComplex.isZero_single_obj_X (.up ℤ) j X i (by omega)

namespace Bounded

/-- Lift the stock single-complex functor to the same original bounded full subcategory. -/
def single (j : ℤ) : E ⥤ Bounded E :=
  ObjectProperty.lift (CochainComplex.bounded E)
    (HomologicalComplex.single E (.up ℤ) j) (bounded_single E j)

/-- The entire raw functor projection is the same original single-complex functor. -/
@[simp]
theorem single_comp_ι (j : ℤ) :
    single E j ⋙ ι E = HomologicalComplex.single E (.up ℤ) j := rfl

/-- Every bounded single object is literally the same original raw single object. -/
@[simp]
theorem single_obj_obj (j : ℤ) (X : E) :
    ((single E j).obj X).obj = (HomologicalComplex.single E (.up ℤ) j).obj X := rfl

/-- Every complete bounded single map is literally the same original raw single map. -/
@[simp]
theorem single_map_hom (j : ℤ) {X Y : E} (f : X ⟶ Y) :
    ((single E j).map f).hom = (HomologicalComplex.single E (.up ℤ) j).map f := rfl

end Bounded

end CochainComplex

end
