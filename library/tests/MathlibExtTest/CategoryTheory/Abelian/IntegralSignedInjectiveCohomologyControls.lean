/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.SignedCohomologyTargetShift
public import MathlibExt.Algebra.Homology.DerivedCategory.SignedTargetCochainCoefficientNaturality
public import MathlibExtTest.CategoryTheory.Abelian.IntegralModFourInjectiveCoefficientControls

/-!
# Integral coefficient classes in every target shift

The native injective model of ZMod 4 carries a class with a nonzero doubled
coefficient image and a zero twice-doubled image. Those two properties remain
true in every integer target shift, for the actual shifted coefficient map.
The classes with original readouts 1 and 3 remain distinct in shifted
cohomology, including the positive and negative odd shifts.

The argument uses the signed quotient shift and its existing inverse.
No injectivity or projectivity hypothesis is placed on the shifted model.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Category
open CochainComplex.HomComplex
open IntegralModFourInjectiveCoefficientControls

namespace IntegralSignedInjectiveCohomologyControls

private lemma rightShiftClass_injective (a n' : ℤ) (hn : n' + a = 0) :
    Function.Injective (CohomologyClass.rightShiftAddHom
      (K := (CochainComplex.singleFunctor C 0).obj A) (L := model) a n' hn) := by
  intro x y h
  have h' := congrArg (CohomologyClass.rightUnshiftAddHom hn) h
  simpa only [CohomologyClass.rightUnshift_rightShift] using h'

private lemma mk_rightShift_ne_zero
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj A) model (0 : ℤ))
    (hz : CohomologyClass.mk z ≠ 0) (a : ℤ) :
    CohomologyClass.mk (z.rightShift a (-a) (neg_add_cancel a)) ≠ 0 := by
  intro h
  apply hz
  apply rightShiftClass_injective a (-a) (neg_add_cancel a)
  simpa only [CohomologyClass.rightShiftAddHom_mk, map_zero] using h

private lemma mk_rightShift_eq_zero
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj A) model (0 : ℤ))
    (hz : CohomologyClass.mk z = 0) (a : ℤ) :
    CohomologyClass.mk (z.rightShift a (-a) (neg_add_cancel a)) = 0 := by
  have h := congrArg (CohomologyClass.rightShiftAddHom a (-a) (neg_add_cancel a)) hz
  simpa only [CohomologyClass.rightShiftAddHom_mk, map_zero] using h

/-- One original cocycle has a nonzero doubled class in every integer target shift. -/
lemma exists_all_integer_shifted_double_coefficient_classes :
    ∃ z : Cocycle ((CochainComplex.singleFunctor C 0).obj A) model (0 : ℤ),
      ∀ a : ℤ,
        CohomologyClass.mk
          ((z.rightShift a (-a) (neg_add_cancel a)).postcomp (doubleModelMap⟦a⟧')) ≠ 0 ∧
        CohomologyClass.mk
          (((z.rightShift a (-a) (neg_add_cancel a)).postcomp
            (doubleModelMap⟦a⟧')).postcomp (doubleModelMap⟦a⟧')) = 0 := by
  obtain ⟨z, _, _, hz, hzz⟩ := exists_order_four_model_coefficient_cocycle
  refine ⟨z, fun a ↦ ?_⟩
  have h₁ :
      (z.rightShift a (-a) (neg_add_cancel a)).postcomp (doubleModelMap⟦a⟧') =
        (z.postcomp doubleModelMap).rightShift a (-a) (neg_add_cancel a) :=
    (rightShift_cocycle_coefficient z doubleModelMap a (-a) (neg_add_cancel a)).symm
  have h₂ :
      ((z.rightShift a (-a) (neg_add_cancel a)).postcomp
        (doubleModelMap⟦a⟧')).postcomp (doubleModelMap⟦a⟧') =
        ((z.postcomp doubleModelMap).postcomp doubleModelMap).rightShift
          a (-a) (neg_add_cancel a) := by
    rw [h₁]
    exact (rightShift_cocycle_coefficient (z.postcomp doubleModelMap)
      doubleModelMap a (-a) (neg_add_cancel a)).symm
  constructor
  · rw [h₁]
    exact mk_rightShift_ne_zero (z.postcomp doubleModelMap) hz a
  · rw [h₂]
    exact mk_rightShift_eq_zero ((z.postcomp doubleModelMap).postcomp doubleModelMap) hzz a

/-- The original readouts 1 and 3 give distinct cohomology classes in every target shift. -/
lemma exists_all_integer_shifted_distinct_signed_classes :
    ∃ z z' : Cocycle ((CochainComplex.singleFunctor C 0).obj A) model (0 : ℤ),
      (CohomologyClass.mk z).toShiftedHom =
        firstClass.hom ≫ (DerivedCategory.Q.map augmentation)⟦(0 : ℤ)⟧' ∧
      (CohomologyClass.mk z').toShiftedHom =
        thirdClass.hom ≫ (DerivedCategory.Q.map augmentation)⟦(0 : ℤ)⟧' ∧
      ∀ a : ℤ,
        CohomologyClass.mk (z.rightShift a (-a) (neg_add_cancel a)) ≠
          CohomologyClass.mk (z'.rightShift a (-a) (neg_add_cancel a)) := by
  obtain ⟨z, z', hz, hz', hne, _⟩ := exists_distinct_signed_model_cocycles
  refine ⟨z, z', hz, hz', fun a h ↦ hne ?_⟩
  apply rightShiftClass_injective a (-a) (neg_add_cancel a)
  simpa only [CohomologyClass.rightShiftAddHom_mk] using h

/-- Both odd target shifts retain the distinction between the original readouts 1 and 3. -/
lemma exists_positive_negative_odd_shift_distinct_cohomology :
    ∃ z z' : Cocycle ((CochainComplex.singleFunctor C 0).obj A) model (0 : ℤ),
      CohomologyClass.mk (z.rightShift 1 (-1) rfl) ≠
        CohomologyClass.mk (z'.rightShift 1 (-1) rfl) ∧
      CohomologyClass.mk (z.rightShift (-1) 1 rfl) ≠
        CohomologyClass.mk (z'.rightShift (-1) 1 rfl) := by
  obtain ⟨z, z', _, _, h⟩ := exists_all_integer_shifted_distinct_signed_classes
  exact ⟨z, z', h 1, h (-1)⟩

end IntegralSignedInjectiveCohomologyControls
