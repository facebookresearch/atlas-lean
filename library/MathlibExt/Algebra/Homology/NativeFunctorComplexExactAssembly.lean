/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeFunctorComplexAssemblyAdditive
public import MathlibExt.Algebra.Homology.PointwiseShortComplexHomologyDetection
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Actual exactness of native complex assembly

The original assembly maps are additive componentwise. Their native
degree evaluations are the original postcomposition degree functors.
Native complex degreewise exactness and original functor-category
evaluation then retain exactness of actual short sequences. This is
intrinsic exactness of complexes, not exactness of a homology functor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uJ vJ uD vD uI

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

variable {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {ι : Type uI} {c : ComplexShape ι}

/-- Original degree evaluation of assembled rows is native degreewise postcomposition. -/
theorem ofFunctorShortComplex_eval
    (S : ShortComplex (J ⥤ HomologicalComplex D c)) (i : ι) :
    (S.map functorToComplexOfFunctors).map (eval (J ⥤ D) c i) =
      S.map ((Functor.whiskeringRight J (HomologicalComplex D c) D).obj (eval D c i)) := by
  rfl

/-- Original twofold evaluation is the actual degreewise row at each family object. -/
theorem ofFunctorShortComplex_eval_component
    (S : ShortComplex (J ⥤ HomologicalComplex D c)) (i : ι) (j : J) :
    ((S.map functorToComplexOfFunctors).map (eval (J ⥤ D) c i)).map
        ((evaluation J D).obj j) =
      (S.map ((evaluation J (HomologicalComplex D c)).obj j)).map (eval D c i) := by
  rfl

/-- Actual original row exactness is equivalent to exactness of the assembled complex sequence. -/
theorem ofFunctorShortComplex_exact_iff
    (S : ShortComplex (J ⥤ HomologicalComplex D c)) :
    (S.map functorToComplexOfFunctors).Exact ↔ S.Exact := by
  rw [exact_iff_degreewise_exact, ShortComplex.exact_iff_evaluations]
  simp only [ShortComplex.exact_iff_evaluations, ofFunctorShortComplex_eval_component,
    exact_iff_degreewise_exact]
  exact forall_comm

/-- Actual original component rows detect exactness of the assembled sequence in every degree. -/
theorem ofFunctorShortComplex_exact_iff_components
    (S : ShortComplex (J ⥤ HomologicalComplex D c)) :
    (S.map functorToComplexOfFunctors).Exact ↔ ∀ j : J, ∀ i : ι,
      ((S.map ((evaluation J (HomologicalComplex D c)).obj j)).map (eval D c i)).Exact := by
  rw [ofFunctorShortComplex_exact_iff, ShortComplex.exact_iff_evaluations]
  simp only [exact_iff_degreewise_exact]

/-- Actual pointwise degreewise exact original rows earn assembled exactness. -/
theorem ofFunctorShortComplex_exact_of_components
    (S : ShortComplex (J ⥤ HomologicalComplex D c))
    (h : ∀ j : J, ∀ i : ι,
      ((S.map ((evaluation J (HomologicalComplex D c)).obj j)).map (eval D c i)).Exact) :
    (S.map functorToComplexOfFunctors).Exact :=
  (ofFunctorShortComplex_exact_iff_components S).mpr h

/-- Original actual exactness reflects from assembly without a supplied comparison isomorphism. -/
theorem originalShortComplex_exact_of_assembly
    (S : ShortComplex (J ⥤ HomologicalComplex D c))
    (h : (S.map functorToComplexOfFunctors).Exact) : S.Exact :=
  (ofFunctorShortComplex_exact_iff S).mp h

end HomologicalComplex
