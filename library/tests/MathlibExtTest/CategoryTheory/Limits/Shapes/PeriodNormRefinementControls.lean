/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPolynomialNormRefinement
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPeriodNormComposition
public import MathlibExtTest.CategoryTheory.Limits.Shapes.FiniteWordSixCoefficientObstructions

/-!
# Actual integer and Mod6 norm-refinement boundary controls

The integer scalar-one refined primitive has nonzero native boundary and
residue \(-2\). Both scalar-two and scalar-three refined native primitives over
\(\mathbb Z/6\) also have nonzero boundary classes. For scalar three, evaluation
at \(X=1\) is zero even though the actual class \(-3(1+X)\) is nonzero.

The standard unit-word quotients change from zero at period one to nonzero at
period two, while the original kernel-refinement map is invertible. The
integral nonflat coefficient control remains separate and retained.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Limits.PeriodicGeneral
open CategoryTheory.Limits.PeriodicGeneral.FiniteExact
open CategoryTheory.Limits.PeriodicGeneral.FiniteExact.PolynomialCoefficient
open CategoryTheory.Limits.PeriodicGeneral.NormRefinement
open CategoryTheory.Limits.PeriodicGeneral.NormRefinement.Polynomial
open MathlibExtTest.FiniteWordSixCoefficientObstructions

namespace MathlibExtTest.PeriodNormRefinementControls

/-- **The integer refined primitive is nonzero and has residue minus two.**
For \(R=\mathbb Z\), \(a=1\), and the actual twice-repeated polynomial word,
\[
\partial_2(x^{[2]}(1))\ne0,\qquad\bar e_2(\partial_2(x^{[2]}(1)))=-2.
\]
The negative native boundary class and its actual residue are both retained.

Source: derived here. -/
theorem integer_refined_primitive :
    (twiceKernelPoint ℤ 1 ≫ (twiceCoefficients ℤ 1).boundary (by decide)).hom
        (1 : Polynomial ℤ) ≠ 0 ∧
    ((twiceKernelPoint ℤ 1 ≫ (twiceCoefficients ℤ 1).boundary (by decide)) ≫
      twiceResidue ℤ 1).hom (1 : Polynomial ℤ) = -2 := by
  exact ⟨twicePointBoundary_one_ne_zero ℤ 1 (by decide),
    by simpa using twiceBoundary_residue_one ℤ 1⟩

/-- **Both zero-divisor refined primitive classes are actually nonzero.**
For \(R=\mathbb Z/6\) and the two original scalar choices,
\[
\partial_{2,2}(x^{[2]}(1))\ne0,\qquad
\partial_{2,3}(x^{[2]}(1))\ne0.
\]
The proof uses the actual monic norm map, not a nonzero residue convention.

Source: derived here. -/
theorem mod_six_both_refined_primitives_ne_zero :
    (twiceKernelPoint (ZMod 6) 2 ≫ (twiceCoefficients (ZMod 6) 2).boundary (by decide)).hom
        (1 : Polynomial (ZMod 6)) ≠ 0 ∧
    (twiceKernelPoint (ZMod 6) 3 ≫ (twiceCoefficients (ZMod 6) 3).boundary (by decide)).hom
        (1 : Polynomial (ZMod 6)) ≠ 0 := by
  exact ⟨twicePointBoundary_one_ne_zero (ZMod 6) 2 (by decide),
    twicePointBoundary_one_ne_zero (ZMod 6) 3 (by decide)⟩

/-- **Scalar-three has a nonzero actual refined boundary but zero evaluation.**
For \(R=\mathbb Z/6\), the actual native class is \(-3(1+X)\), and
\[
\partial_{2,3}(x^{[2]}(1))\ne0,\qquad
\bar e_2(\partial_{2,3}(x^{[2]}(1)))=-6=0.
\]
Thus this actual evaluation detector does not reflect refined boundary vanishing.

Source: derived here. -/
theorem mod_six_three_nonzero_with_zero_residue :
    (twiceKernelPoint (ZMod 6) 3 ≫ (twiceCoefficients (ZMod 6) 3).boundary (by decide)).hom
        (1 : Polynomial (ZMod 6)) ≠ 0 ∧
    ((twiceKernelPoint (ZMod 6) 3 ≫ (twiceCoefficients (ZMod 6) 3).boundary (by decide)) ≫
      twiceResidue (ZMod 6) 3).hom (1 : Polynomial (ZMod 6)) = 0 := by
  exact ⟨mod_six_both_refined_primitives_ne_zero.2,
    by simpa only [show -((2 : ZMod 6) * 3) = 0 by decide] using
      twiceBoundary_residue_one (ZMod 6) 3⟩

/-- **Scalar-two retains its actual nonzero refined evaluation.**
For \(R=\mathbb Z/6\), \(a=2\),
\[
\bar e_2(\partial_{2,2}(x^{[2]}(1)))=-4\ne0.
\]
This complements the scalar-three zero-residue case on the same original module.

Source: derived here. -/
theorem mod_six_two_residue_ne_zero :
    ((twiceKernelPoint (ZMod 6) 2 ≫ (twiceCoefficients (ZMod 6) 2).boundary (by decide)) ≫
      twiceResidue (ZMod 6) 2).hom (1 : Polynomial (ZMod 6)) ≠ 0 := by
  rw [twiceBoundary_residue_one]
  decide

/-- **The actual Mod6 unit-word quotient changes under period refinement.**
For \(R=\mathbb Z/6\), the original unit-word relation is epic and its quotient
is zero, while the actual twice-repeated unit-word quotient is nonzero:
\[
\operatorname{coker}\rho_1=0,\qquad\operatorname{coker}\rho_2\ne0.
\]
The latter is the actual geometric norm quotient, detected at \(X=-1\).

Source: derived here. -/
theorem mod_six_unit_quotient_change :
    IsZero (cokernel (finiteRelation (P (ZMod 6)) (P (ZMod 6))
      (SequentialPolynomial.scalar (ZMod 6) Polynomial.X) 1
        (fun _ : Fin 1 => 𝟙 (P (ZMod 6))))) ∧
    ¬ IsZero (cokernel (finiteRelation (P (ZMod 6)) (P (ZMod 6))
      (SequentialPolynomial.scalar (ZMod 6) Polynomial.X) 2
        (repeatedWord (by decide) (fun _ : Fin 1 => 𝟙 (P (ZMod 6))) 2))) := by
  exact ⟨unitWord_cokernel_isZero (ZMod 6), repeatedUnitWord_cokernel_not_isZero (ZMod 6)⟩

/-- **The original integer kernel refinement is an actual isomorphism.**
For the original polynomial unit word over \(\mathbb Z\),
\[
\operatorname{IsIso}(K_{1,2}).
\]
The actual homogeneous left limit is proved zero by the published polynomial
coefficient-shift theorem; no kernel comparison is assumed as an outcome.

Source: derived here. -/
theorem integer_kernel_refinement_isIso :
    IsIso (refinementKernelMap (P ℤ) (P ℤ) (SequentialPolynomial.scalar ℤ Polynomial.X)
      1 (by decide) (fun _ : Fin 1 => 𝟙 (P ℤ)) 2) :=
  refinementKernelMap_isIso _ _ _ _ (by decide) _ 2 (by decide)
    (PeriodTwo.positiveLeft_isZero ℤ)

/-- **The retained integral nonflatness coexists with genuine refined classes.**
For the original integral coefficient module \(\mathbb Z/6\),
\[
\neg\operatorname{Flat}_{\mathbb Z}(\mathbb Z/6),
\]
and both actual scalar-two/three refined native primitive classes are nonzero.
This retains the genuine integral coefficient control without changing its ring.

Source: derived here. -/
theorem integral_nonflat_and_refined_mod_six_controls :
    ¬ Module.Flat ℤ (ZMod 6) ∧
      (twiceKernelPoint (ZMod 6) 2 ≫ (twiceCoefficients (ZMod 6) 2).boundary (by decide)).hom
          (1 : Polynomial (ZMod 6)) ≠ 0 ∧
      (twiceKernelPoint (ZMod 6) 3 ≫ (twiceCoefficients (ZMod 6) 3).boundary (by decide)).hom
          (1 : Polynomial (ZMod 6)) ≠ 0 := by
  exact ⟨integral_mod_six_not_flat, mod_six_both_refined_primitives_ne_zero⟩

end MathlibExtTest.PeriodNormRefinementControls
