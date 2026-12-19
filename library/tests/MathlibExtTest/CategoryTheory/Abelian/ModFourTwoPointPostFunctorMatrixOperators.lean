/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientPostFunctorCommutators
public import MathlibExtTest.CategoryTheory.Abelian.ModFourTwoPointPostFunctorReadouts
public import MathlibExtTest.CategoryTheory.Abelian.ModFourTensorCoefficientMatrixTests
public import MathlibExt.Algebra.Homology.HomComplex.ProjectiveHomologyReaderNaturality

/-!
# Actual noncommuting nonflat matrix operators after the nonfull postfunctor

The retained two-coordinate tensor computation has two original quotient actions
which do not commute. The existing native projective reader converts this exact
closed control to noncommuting ordinary homology operators. The exact faithful
nonfull two-point postfunctor then retains their nonzero commutator by the actual
native operator-comparison criterion. No mapped projectivity is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open CochainComplex CochainComplex.HomComplex

namespace MathlibExtTest.ModFourTwoPointPostFunctorMatrixOperators

open MathlibExtTest.ModFourAllPositiveExt
open MathlibExtTest.ModFourDoubleComplexProjective
open MathlibExtTest.ModFourTensorCoefficientMatrix
open MathlibExtTest.ModFourTwoPointPostFunctorReadouts

private instance : twoPointPostFunctor.Additive := by
  constructor
  intro X Y f g
  rfl

private instance : twoPointPostFunctor.Faithful := by infer_instance
private instance : PreservesFiniteLimits twoPointPostFunctor := by infer_instance
private instance : PreservesFiniteColimits twoPointPostFunctor := by infer_instance
private instance : tensorVectorCoefficient.Additive := by infer_instance

private lemma original_matrix_homology_noncommute (n : ℤ) :
    HomologicalComplex.homologyMap ((coefficientA.mapHomologicalComplex (.up ℤ)).app doubleComplex) n ≫
        HomologicalComplex.homologyMap ((coefficientB.mapHomologicalComplex (.up ℤ)).app doubleComplex) n ≠
      HomologicalComplex.homologyMap ((coefficientB.mapHomologicalComplex (.up ℤ)).app doubleComplex) n ≫
        HomologicalComplex.homologyMap ((coefficientA.mapHomologicalComplex (.up ℤ)).app doubleComplex) n := by
  intro h
  apply coefficient_actions_noncommute n
  apply (projectiveHomologyReader P vectorComplex n).injective
  simp only [projectiveHomologyReader_complex_naturality, Category.assoc]
  exact congrArg (fun f => projectiveHomologyReader P vectorComplex n (coordinateClassZero n) ≫ f) h

/-- **The actual exact faithful nonfull postfunctor retains the nonzero nonflat matrix commutator.**
Fix $R=\mathbb Z/4$, $M=\mathbb Z/2$, $V=M^2$, actual nonflat
$U=V\otimes_R-$, retained $E_{12},E_{21}$ coefficient maps $a,b:U\to U$,
original unbounded $K^n=R,d_K=2$, native exact faithful nonfull two-point $G$
and $n\in\mathbb Z$. The direct postcomposed ordinary homology operators
$A_G=H^n((aG)_K)$ and $B_G=H^n((bG)_K)$ have
$A_G;B_G-B_G;A_G\ne0$.
The retained original quotient actions, native reader from the actual free source
$P=R$, and proved postfunctor commutation reflection give this genuine control.
Projectivity of $U(P)$ or $G(U(P))$ is absent, and no noncommutation is premised.

Source: derived here. -/
lemma twoPoint_nonflat_matrix_commutator_ne_zero (n : ℤ) :
    HomologicalComplex.homologyMap
        (((Functor.whiskerRight coefficientA twoPointPostFunctor).mapHomologicalComplex (.up ℤ)).app
          doubleComplex) n ≫
        HomologicalComplex.homologyMap
          (((Functor.whiskerRight coefficientB twoPointPostFunctor).mapHomologicalComplex (.up ℤ)).app
            doubleComplex) n -
      HomologicalComplex.homologyMap
        (((Functor.whiskerRight coefficientB twoPointPostFunctor).mapHomologicalComplex (.up ℤ)).app
          doubleComplex) n ≫
        HomologicalComplex.homologyMap
          (((Functor.whiskerRight coefficientA twoPointPostFunctor).mapHomologicalComplex (.up ℤ)).app
            doubleComplex) n ≠ 0 := by
  intro h
  apply original_matrix_homology_noncommute n
  apply (coefficientPostFunctor_operators_commute_iff tensorVectorCoefficient twoPointPostFunctor
    coefficientA coefficientB doubleComplex n).1
  exact sub_eq_zero.mp h

end MathlibExtTest.ModFourTwoPointPostFunctorMatrixOperators
