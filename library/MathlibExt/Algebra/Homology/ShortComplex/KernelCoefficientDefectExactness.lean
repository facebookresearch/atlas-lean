/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.KernelCoefficientDefects

/-!
# The exact source-to-comparison obstruction row

For additive F : C ⥤ D, a short complex S and P in C, write A = Hom(P,ker S.g),
B = Hom(F(P),F(ker S.g)) and E = Hom(F(P),ker F(S.g)). The maps A → B → E are the
native coefficient map and postcomposition with the kernel comparison κ. The row
B/im(A) → E/im(A → E) → E/im(B → E) → 0 is exact. Its final quotient map is
surjective without any exactness, fullness or preservation assumption on F.
A class in the middle quotient vanishes in the final quotient precisely when
it has an intermediate kernel Hom representative.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.KernelCoefficientDefects

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {S : ShortComplex C} [HasKernel S.g] (P : C)
  (F : C ⥤ D) [F.Additive] [HasKernel (F.map S.g)]

/-- The comparison-defect map is surjective: both quotients use the same
representatives in Hom(F(P),ker F(S.g)). -/
theorem comparisonDefectMap_surjective :
    Function.Surjective (comparisonDefectMap (S := S) P F) := by
  intro z
  refine QuotientAddGroup.induction_on z ?_
  intro k
  exact ⟨QuotientAddGroup.mk k, rfl⟩

/-- A coefficient obstruction z vanishes in the comparison quotient exactly when
z is the source-defect image of an intermediate morphism b : F(P) → F(ker S.g). -/
theorem comparisonDefectMap_eq_zero_iff
    (z : (F.obj P ⟶ kernel (F.map S.g)) ⧸
      (kernelFiberCoefficientHomMap (S := S) P F).range) :
    comparisonDefectMap (S := S) P F z = 0 ↔
      ∃ b : F.obj P ⟶ F.obj (kernel S.g),
        sourceDefectMap (S := S) P F (QuotientAddGroup.mk b) = z := by
  refine QuotientAddGroup.induction_on z ?_
  intro k
  constructor
  · intro h
    rw [comparisonDefectMap_mk, QuotientAddGroup.eq_zero_iff] at h
    obtain ⟨b, hb⟩ := h
    exact ⟨b, by rw [sourceDefectMap_mk, hb]⟩
  · rintro ⟨b, hb⟩
    rw [← hb]
    exact comparisonDefectMap_sourceDefectMap (S := S) P F (QuotientAddGroup.mk b)

/-- The image of source defects is the kernel of the comparison-defect map.
No lifting property of F or of P is assumed. -/
theorem sourceDefectMap_range_eq_kernel :
    (sourceDefectMap (S := S) P F).range =
      (comparisonDefectMap (S := S) P F).ker := by
  apply SetLike.ext
  intro z
  constructor
  · rintro ⟨x, rfl⟩
    exact comparisonDefectMap_sourceDefectMap (S := S) P F x
  · intro hz
    obtain ⟨b, hb⟩ := (comparisonDefectMap_eq_zero_iff (S := S) P F z).mp hz
    exact ⟨QuotientAddGroup.mk b, hb⟩

/-- Every coefficient obstruction is a source-defect image exactly when
postcomposition with κ is surjective on the fixed source F(P). -/
theorem sourceDefectMap_surjective_iff :
    Function.Surjective (sourceDefectMap (S := S) P F) ↔
      Function.Surjective
        (Preadditive.rightComp (F.obj P) (kernelComparison S.g F)) := by
  constructor
  · intro h k
    obtain ⟨z, hz⟩ := h (QuotientAddGroup.mk k)
    have hk : comparisonDefectMap (S := S) P F (QuotientAddGroup.mk k) = 0 := by
      rw [← hz]
      exact comparisonDefectMap_sourceDefectMap (S := S) P F z
    rw [comparisonDefectMap_mk, QuotientAddGroup.eq_zero_iff] at hk
    exact hk
  · intro h z
    refine QuotientAddGroup.induction_on z ?_
    intro k
    obtain ⟨b, hb⟩ := h k
    exact ⟨QuotientAddGroup.mk b, by rw [sourceDefectMap_mk, hb]⟩

/-- If a target difference is not in the comparison image, its coefficient
obstruction is nonzero. This separates comparison failure from source fullness. -/
theorem coefficient_class_ne_zero_of_comparison
    (k : F.obj P ⟶ kernel (F.map S.g))
    (hk : k ∉ (Preadditive.rightComp (F.obj P) (kernelComparison S.g F)).range) :
    (QuotientAddGroup.mk k : (F.obj P ⟶ kernel (F.map S.g)) ⧸
      (kernelFiberCoefficientHomMap (S := S) P F).range) ≠ 0 := by
  intro h
  rw [QuotientAddGroup.eq_zero_iff] at h
  exact hk (coefficient_range_le_comparison_range (S := S) P F h)

/-- For b : F(P) → F(ker S.g), the class [b ⋆ κ] vanishes in the coefficient
quotient exactly when some original k has the same compared image. -/
theorem sourceDefectMap_mk_eq_zero_iff (b : F.obj P ⟶ F.obj (kernel S.g)) :
    sourceDefectMap (S := S) P F (QuotientAddGroup.mk b) = 0 ↔
      ∃ k : P ⟶ kernel S.g, F.map k ≫ kernelComparison S.g F =
        b ≫ kernelComparison S.g F := by
  rw [sourceDefectMap_mk, QuotientAddGroup.eq_zero_iff]
  rfl

end CategoryTheory.ShortComplex.KernelCoefficientDefects
