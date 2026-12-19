/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.RowFamilyHomologyIndexRetractCoverage
public import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# Exactness of original rows under actual index retract coverage

For an original short-complex-valued family, apply native homology
and test its identity at the selected index objects. Actual retract
coverage recovers the identity at every original object, so native
zero homology characterizes exactness of all rows. The same criterion
applies after any additive coefficient functor, including a nonflat one.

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
  (F : J ⥤ ShortComplex D)

include cover

/-- **Actual index retract coverage detects zero of every original row homology object.**
For L,cover,F as above, suppose H(F_Lk) is zero at each selected
object. Its native identity is zero there, and the actual index retract
coverage reflects zero of the natural identity on F⋙homologyFunctor.
This gives IsZero(H(F_j)) for every original j without index surjectivity.

Source: derived here.
-/
theorem rowFamilyHomology_isZero_of_index_retract_covered
    (h : ∀ k : K, IsZero (F.obj (L.obj k)).homology) :
    ∀ j : J, IsZero (F.obj j).homology := by
  have hid : (𝟙 (F ⋙ homologyFunctor D)) = 0 := by
    apply (natTrans_zero_iff_retract_covered_components L cover
      (𝟙 (F ⋙ homologyFunctor D))).mpr
    intro k
    exact (h k).eq_of_src _ _
  intro j
  apply (IsZero.iff_id_eq_zero _).mpr
  exact congrArg (fun a => a.app j) hid

/-- **Selected original exact rows earn exactness of every retract-covered row.**
For the original family F and its structural index cover, selected
row exactness gives zero native homology there. Reflection of the
actual homology identity gives zero homology at every original index,
and native exact_iff_isZero_homology earns the original row exactness.

Source: derived here.
-/
theorem rowFamilyExact_of_index_retract_covered
    (h : ∀ k : K, (F.obj (L.obj k)).Exact) :
    ∀ j : J, (F.obj j).Exact := by
  have hz := rowFamilyHomology_isZero_of_index_retract_covered L cover F
    (fun k => (exact_iff_isZero_homology _).mp (h k))
  intro j
  exact (exact_iff_isZero_homology _).mpr (hz j)

/-- **Original family exactness is equivalent on an actual retract-covered index.**
For L,cover,F, every original row is exact exactly when each selected
row is exact. The forward implication evaluates the original family;
the reverse uses the earned native homology reflection criterion.

Source: derived here.
-/
theorem rowFamilyExact_iff_index_retract_covered :
    (∀ j : J, (F.obj j).Exact) ↔ ∀ k : K, (F.obj (L.obj k)).Exact := by
  constructor
  · intro h k
    exact h (L.obj k)
  · exact rowFamilyExact_of_index_retract_covered L cover F

variable {A : Type uA} [Category.{vA} A] [Abelian A]
  (E : D ⥤ A) [E.Additive]

/-- **Selected actual coefficient-mapped rows detect all mapped row exactness.**
For the same original F and arbitrary additive E:D→A, the native
family F⋙E.mapShortComplex is exact at every original index exactly
when it is exact at the selected objects. This concerns the actual
mapped rows and assumes no preservation of original exactness by E.

Source: derived here.
-/
theorem coefficientRowFamilyExact_iff_index_retract_covered :
    (∀ j : J, ((F.obj j).map E).Exact) ↔
      ∀ k : K, ((F.obj (L.obj k)).map E).Exact := by
  exact rowFamilyExact_iff_index_retract_covered L cover (F ⋙ E.mapShortComplex)

end CategoryTheory.ShortComplex
