/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SplitNeighbourRows.Projectors
public import MathlibExt.Algebra.Homology.ShortComplex.NestedSplittingBiproduct

/-!
# The actual biproduct bicone of a split-neighbour term

The original term is a native bicone on incoming boundary, structural homology and
outgoing boundary. The native bilimit property uses its two supplied splittings.
The middle maps are the original model projection and section, and the differential
uses the outgoing source and incoming target maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace HomologicalComplex.NeighbourSplitRows

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι} {K : HomologicalComplex C c}
  (R : NeighbourSplitRows K)

/-- The actual original term is a native three-object bicone from the two split rows. -/
def termBicone (i : ι) :
    Bicone (Fin.cases (R.B i) (Fin.cases (R.H i) (fun _ : Fin 1 => R.D i))) :=
  ShortComplex.Splitting.nestedBicone (R.boundarySplitting i) (R.termSplitting i)

/-- The two native row splittings give the bilimit property of the actual term. -/
def termBiconeIsBilimit (i : ι) : (R.termBicone i).IsBilimit :=
  ShortComplex.Splitting.nestedBiconeIsBilimit
    (R.boundarySplitting i) (R.termSplitting i)

/-- The structural homology coordinate is the original model projection component. -/
@[simp]
lemma termBicone_homology_projection (i : ι) :
    (R.termBicone i).π 1 = R.projection.f i := rfl

/-- The structural homology inclusion is the original model section component. -/
@[simp]
lemma termBicone_homology_inclusion (i : ι) :
    (R.termBicone i).ι 1 = R.section.f i := rfl

/-- The original edge differential uses the outgoing and incoming maps of the actual bicones. -/
lemma differential_termBicone (i j : ι) (h : c.Rel i j) :
    K.d i j = (R.termBicone i).π 2 ≫ (R.edgeIso i j h).hom ≫
      (R.termBicone j).ι 0 := by
  simpa only [termBicone, ShortComplex.Splitting.nestedBicone, Category.assoc] using
    R.differential i j h

end HomologicalComplex.NeighbourSplitRows
