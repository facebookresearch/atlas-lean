/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.FamilyHomologyIndexRetractCoverage

/-!
# Vanishing of original family homology under index retract coverage

The identity natural map of an original family of complexes gives the
identity of its actual homology functor. Zero identity detection under
actual index-object retract coverage therefore detects vanishing of that
homology at every original index. No comparison with mapped homology or
surjectivity of the index-object function is assumed.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

namespace HomologicalComplex

universe uK vK uJ vJ uD vD uI

variable {K : Type uK} [Category.{vK} K] {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {ι : Type uI} {c : ComplexShape ι}
  (L : K ⥤ J) (cover : ∀ j : J, ∃ k : K, Nonempty (Retract j (L.obj k)))
  (F : J ⥤ HomologicalComplex D c) (i : ι)

include cover

/-- **Zero homology at retract-covered indices detects vanishing at every original index.**
For L,cover,F and i, assume H_i(F_Lk) is zero for every k. The identity
family map has zero homology at those covered components. The actual index
retract theorem detects its zero natural homology map, hence id at every
H_i(F_j) is zero. Native IsZero gives the original objectwise vanishing.

Source: derived here.
-/
theorem familyHomology_isZero_of_index_retract_covered
    (h : ∀ k : K, IsZero ((F.obj (L.obj k)).homology i)) :
    ∀ j : J, IsZero ((F.obj j).homology i) := by
  have hm : whiskerRight (𝟙 F) (homologyFunctor D c i) = 0 :=
    (familyHomology_zero_iff_index_retract_covered L cover (𝟙 F) i).mpr (by
      intro k
      simpa only [NatTrans.id_app, homologyMap_id] using
        (h k).eq_of_src (𝟙 ((F.obj (L.obj k)).homology i)) 0)
  intro j
  apply (IsZero.iff_id_eq_zero _).mpr
  have hj := congrArg (fun a => a.app j) hm
  simpa only [whiskerRight_app, NatTrans.id_app, Functor.map_id, NatTrans.app_zero] using hj

end HomologicalComplex
