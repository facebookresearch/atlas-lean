/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.KernelCoefficientScalarTorsion
public import MathlibExt.Algebra.Homology.ShortComplex.ScalarAnnihilatorTransport
public import MathlibExt.Algebra.Homology.ShortComplex.KernelCoefficientDefectSourceMaps
public import MathlibExt.Algebra.Homology.ShortComplex.KernelCoefficientDefectRowMaps
public import MathlibExt.Algebra.Homology.ShortComplex.KernelCoefficientDefectCoefficientMaps

/-!
# Source, row and coefficient diagrams for scalar defect Bocksteins

The published source and original-row maps of the three-defect row induce its
scalar Bockstein squares. A natural coefficient map σ with only σ_P invertible
also gives a morphism of these rows: the already constructed three quotient maps
and their characteristic squares supply its components. Monic native
kernel comparisons make the source and target defect rows short exact; no global
fullness, exactness of the coefficient functor, or chosen comparison inverse is
required. Bockstein values transport through the annihilator and quotient
maps of these original diagrams.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.KernelCoefficientDefects

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {S : ShortComplex C} [HasKernel S.g] (P : C)
  (F G : C ⥤ D) [F.Additive] [G.Additive]
  [HasKernel (F.map S.g)] [HasKernel (G.map S.g)]

/-- The three actual coefficient quotient maps form a morphism of the defect rows. -/
def defectShortComplexCoefficientMap (σ : F ⟶ G) [IsIso (σ.app P)] :
    defectShortComplex (S := S) P F ⟶ defectShortComplex (S := S) P G where
  τ₁ := AddCommGrpCat.ofHom (sourceDefectCoefficientMap (S := S) P F G σ)
  τ₂ := AddCommGrpCat.ofHom (coefficientDefectCoefficientMap (S := S) P F G σ)
  τ₃ := AddCommGrpCat.ofHom (comparisonDefectCoefficientMap (S := S) P F G σ)
  comm₁₂ := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    exact (sourceDefectMap_coefficient (S := S) P F G σ x).symm
  comm₂₃ := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    exact (comparisonDefectMap_coefficient (S := S) P F G σ x).symm

variable [Mono (kernelComparison S.g F)]

/-- The scalar defect Bockstein acts on the comparison-annihilator subgroup
and source-defect quotient, using the native short exact defect row. -/
def coefficientDefectScalarBockstein (n : ℤ) :
    ScalarTorsion.annihilatorGroup (defectShortComplex (S := S) P F).X₃ n ⟶
      ScalarTorsion.scalarQuotientGroup (defectShortComplex (S := S) P F).X₁ n :=
  ScalarTorsion.annihilatorBockstein (defectShortComplex (S := S) P F)
    (defectShortComplex_shortExact (S := S) P F) n

/-- An original-source map preserves the scalar defect Bockstein, contravariantly in P. -/
@[reassoc]
theorem coefficientDefectScalarBockstein_precomp {Q : C} (u : Q ⟶ P) (n : ℤ) :
    ScalarTorsion.annihilatorMap n (defectShortComplexPrecomp (S := S) P F u).τ₃ ≫
        coefficientDefectScalarBockstein (S := S) Q F n =
      coefficientDefectScalarBockstein (S := S) P F n ≫
        ScalarTorsion.scalarQuotientMap n (defectShortComplexPrecomp (S := S) P F u).τ₁ :=
  ScalarTorsion.annihilatorBockstein_naturality n
    (defectShortComplex_shortExact (S := S) P F)
    (defectShortComplex_shortExact (S := S) Q F)
    (defectShortComplexPrecomp (S := S) P F u)

/-- Original-source transport preserves a zero scalar defect Bockstein value. -/
theorem coefficientDefectScalarBockstein_precomp_zero {Q : C} (u : Q ⟶ P) (n : ℤ)
    (x : ScalarTorsion.annihilatorGroup (defectShortComplex (S := S) P F).X₃ n)
    (hx : coefficientDefectScalarBockstein (S := S) P F n x = 0) :
    coefficientDefectScalarBockstein (S := S) Q F n
      (ScalarTorsion.annihilatorMap n (defectShortComplexPrecomp (S := S) P F u).τ₃ x) = 0 :=
  ScalarTorsion.annihilatorBockstein_zero_value_map n
    (defectShortComplex_shortExact (S := S) P F)
    (defectShortComplex_shortExact (S := S) Q F)
    (defectShortComplexPrecomp (S := S) P F u) x hx

variable [Mono (kernelComparison S.g G)]

/-- A natural coefficient map with σ_P invertible preserves the scalar defect Bockstein. -/
@[reassoc]
theorem coefficientDefectScalarBockstein_coefficient (σ : F ⟶ G) [IsIso (σ.app P)]
    (n : ℤ) :
    ScalarTorsion.annihilatorMap n (defectShortComplexCoefficientMap (S := S) P F G σ).τ₃ ≫
        coefficientDefectScalarBockstein (S := S) P G n =
      coefficientDefectScalarBockstein (S := S) P F n ≫
        ScalarTorsion.scalarQuotientMap n
          (defectShortComplexCoefficientMap (S := S) P F G σ).τ₁ :=
  ScalarTorsion.annihilatorBockstein_naturality n
    (defectShortComplex_shortExact (S := S) P F)
    (defectShortComplex_shortExact (S := S) P G)
    (defectShortComplexCoefficientMap (S := S) P F G σ)

section OriginalRow

variable {T : ShortComplex C} [HasKernel T.g] [HasKernel (F.map T.g)]
  [Mono (kernelComparison T.g F)]

/-- An original short-complex morphism preserves the scalar defect Bockstein. -/
@[reassoc]
theorem coefficientDefectScalarBockstein_row (φ : S ⟶ T) (n : ℤ) :
    ScalarTorsion.annihilatorMap n (defectShortComplexRowMap P F φ).τ₃ ≫
        coefficientDefectScalarBockstein (S := T) P F n =
      coefficientDefectScalarBockstein (S := S) P F n ≫
        ScalarTorsion.scalarQuotientMap n (defectShortComplexRowMap P F φ).τ₁ :=
  ScalarTorsion.annihilatorBockstein_naturality n
    (defectShortComplex_shortExact (S := S) P F)
    (defectShortComplex_shortExact (S := T) P F)
    (defectShortComplexRowMap P F φ)

end OriginalRow

end CategoryTheory.ShortComplex.KernelCoefficientDefects
