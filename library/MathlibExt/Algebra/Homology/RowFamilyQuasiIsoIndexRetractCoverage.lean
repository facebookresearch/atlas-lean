/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.RowFamilyExactnessIndexRetractCoverage
public import Mathlib.Algebra.Homology.ShortComplex.Retract

/-!
# Original row quasi-isomorphisms and exactness through retract-covered indices

An actual index retract gives a native retract of each component arrow
of a short-complex-valued natural transformation. Native quasi-isomorphism
stability reflects selected components, and the resulting actual homology
isomorphisms transport original exactness. No row-map inverse, expected
homology chart or coefficient exactness is assumed.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uK vK uJ vJ uD vD uA vA

variable {K : Type uK} [Category.{vK} K] {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (L : K ⥤ J) (cover : ∀ j : J, ∃ k : K, Nonempty (Retract j (L.obj k)))
  {F G : J ⥤ ShortComplex D} (a : F ⟶ G)

include cover

/-- **Actual selected row quasi-isomorphisms reflect to every original component.**
For L,cover,F,G,a as above, suppose a_Lk is a quasi-isomorphism for
every selected k. Naturality along the original index retract gives
native retractArrowApp, and native quasiIso_of_retract earns QuasiIso(a_j)
at each original j. No supplied component inverse is needed.

Source: derived here.
-/
theorem rowFamilyQuasiIso_of_index_retract_covered
    (h : ∀ k : K, QuasiIso (a.app (L.obj k))) :
    ∀ j : J, QuasiIso (a.app j) := by
  intro j
  obtain ⟨k, ⟨r⟩⟩ := cover j
  letI := h k
  exact quasiIso_of_retract (a.retractArrowApp r)

/-- **Original row-family quasi-isomorphisms are equivalent on the retract-covered selection.**
For the same original family arrow, every component a_j is a
quasi-isomorphism exactly when every selected a_Lk is. The actual index
retract provides the reverse implication without object surjectivity.

Source: derived here.
-/
theorem rowFamilyQuasiIso_iff_index_retract_covered :
    (∀ j : J, QuasiIso (a.app j)) ↔ ∀ k : K, QuasiIso (a.app (L.obj k)) := by
  constructor
  · intro h k
    exact h (L.obj k)
  · exact rowFamilyQuasiIso_of_index_retract_covered L cover a

/-- **Selected original quasi-isomorphisms transport exactness at every original index.**
For L,cover,F,G,a and selected quasi-isomorphisms h, each actual a_j
induces an invertible native homology map. Native QuasiIso.exact_iff
then identifies exactness of the original rows F_j and G_j at every j.

Source: derived here.
-/
theorem rowFamilyExact_iff_of_index_retract_covered_quasiIso
    (h : ∀ k : K, QuasiIso (a.app (L.obj k))) :
    ∀ j : J, (F.obj j).Exact ↔ (G.obj j).Exact := by
  intro j
  letI := rowFamilyQuasiIso_of_index_retract_covered L cover a h j
  exact QuasiIso.exact_iff (a.app j)

/-- **Selected exact source rows and original quasi-isomorphisms earn all target exactness.**
For the same original family map, assume F_Lk is exact and a_Lk is a
quasi-isomorphism at each selected k. Retract coverage earns exactness
of every F_j and QuasiIso(a_j); actual homology transport then gives
exactness of every original target row G_j.

Source: derived here.
-/
theorem targetRowFamilyExact_of_selected_source_exact_quasiIso
    (hF : ∀ k : K, (F.obj (L.obj k)).Exact)
    (h : ∀ k : K, QuasiIso (a.app (L.obj k))) :
    ∀ j : J, (G.obj j).Exact := by
  intro j
  exact (rowFamilyExact_iff_of_index_retract_covered_quasiIso L cover a h j).mp
    (rowFamilyExact_of_index_retract_covered L cover F hF j)

variable {A : Type uA} [Category.{vA} A] [Abelian A]
  (E : D ⥤ A) [E.Additive]

/-- **Actual coefficient-mapped row quasi-isomorphisms are detected by the same structural index.**
For any additive E:D→A, map the original rows and a first. Selected
quasi-isomorphisms of E(a_Lk) are equivalent to quasi-isomorphisms of
every E(a_j). This criterion retains the original mapped rows and does
not require E to preserve original homology or exactness.

Source: derived here.
-/
theorem coefficientRowFamilyQuasiIso_iff_index_retract_covered :
    (∀ j : J, QuasiIso (E.mapShortComplex.map (a.app j))) ↔
      ∀ k : K, QuasiIso (E.mapShortComplex.map (a.app (L.obj k))) := by
  exact rowFamilyQuasiIso_iff_index_retract_covered L cover (whiskerRight a E.mapShortComplex)

end CategoryTheory.ShortComplex
