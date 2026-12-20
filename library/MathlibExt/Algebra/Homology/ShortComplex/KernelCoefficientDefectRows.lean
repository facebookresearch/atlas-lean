/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.KernelCoefficientDefectMonicity
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Category.Grp.Abelian

/-!
# The exact coefficient-defect short complex

For additive F : C ⥤ D and a fixed original kernel, the quotient maps form an
exact short complex of abelian groups. The final map is always epic. If the
particular kernel comparison is monic, the first map is monic as well, giving a
short exact row. These are the source-image, combined coefficient and comparison
quotients of the actual kernel Hom maps; no quotient model or outcome is assumed.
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

/-- The source, combined and comparison defects form the short complex
B/im F → E/im((- ⋆ κ)F) → E/im(- ⋆ κ), where B and E are the fixed-source Hom groups. -/
def defectShortComplex : ShortComplex AddCommGrpCat.{vD} where
  X₁ := AddCommGrpCat.of (sourceDefect (S := S) P F)
  X₂ := AddCommGrpCat.of ((F.obj P ⟶ kernel (F.map S.g)) ⧸
    (kernelFiberCoefficientHomMap (S := S) P F).range)
  X₃ := AddCommGrpCat.of (comparisonDefect (S := S) P F)
  f := AddCommGrpCat.ofHom (sourceDefectMap (S := S) P F)
  g := AddCommGrpCat.ofHom (comparisonDefectMap (S := S) P F)
  zero := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    change comparisonDefectMap (S := S) P F (sourceDefectMap (S := S) P F x) = 0
    exact comparisonDefectMap_sourceDefectMap (S := S) P F x

/-- The defect short complex is exact at the combined coefficient quotient.
An element in the last map's kernel has an intermediate kernel primitive. -/
theorem defectShortComplex_exact : (defectShortComplex (S := S) P F).Exact := by
  apply (defectShortComplex (S := S) P F).ab_exact_iff.mpr
  intro z hz
  change comparisonDefectMap (S := S) P F z = 0 at hz
  obtain ⟨v, hv⟩ := (comparisonDefectMap_eq_zero_iff (S := S) P F z).1 hz
  exact ⟨QuotientAddGroup.mk v, hv⟩

/-- The last map of the defect row is epic because representatives are unchanged. -/
instance defectShortComplex_epi_g : Epi (defectShortComplex (S := S) P F).g := by
  apply (AddCommGrpCat.epi_iff_surjective _).2
  exact comparisonDefectMap_surjective (S := S) P F

/-- For monic κ, the first map of the defect row is monic by cancellation. -/
instance defectShortComplex_mono_f [Mono (kernelComparison S.g F)] :
    Mono (defectShortComplex (S := S) P F).f := by
  apply (AddCommGrpCat.mono_iff_injective _).2
  exact sourceDefectMap_injective (S := S) P F

/-- A monic kernel comparison gives a short exact source-to-comparison defect row. -/
theorem defectShortComplex_shortExact [Mono (kernelComparison S.g F)] :
    (defectShortComplex (S := S) P F).ShortExact where
  exact := defectShortComplex_exact (S := S) P F
  mono_f := inferInstance
  epi_g := inferInstance

/-- In the monic-comparison case, the final quotient map is the categorical
cokernel of the source-defect map. -/
def defectShortComplex_gIsCokernel [Mono (kernelComparison S.g F)] :
    IsColimit (CokernelCofork.ofπ (defectShortComplex (S := S) P F).g
      (defectShortComplex (S := S) P F).zero) :=
  (defectShortComplex_shortExact (S := S) P F).gIsCokernel

end CategoryTheory.ShortComplex.KernelCoefficientDefects
