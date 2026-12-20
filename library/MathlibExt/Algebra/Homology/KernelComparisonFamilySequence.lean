/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.KernelComparisonSixTermFunctor
public import MathlibExt.Algebra.Homology.ShortComplex.ExactEvaluation

/-!
# Arbitrary diagrams of complete kernel-comparison sequences

A diagram of original arrows is sent to a diagram of complete comparison sequences.
Flipping that diagram yields one exact six-term sequence in the functor category.
Evaluation retains every original map, including the signed connecting component.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe vJ uJ vC uC vD uD vE uE

namespace CategoryTheory.Functor

open CategoryTheory Limits

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]
  [∀ x : Arrow C, PreservesColimit (parallelPair (kernelComparison x.hom F) 0) G]
  (Q : J ⥤ Arrow C)

/-- The complete comparison diagram is read as a six-term sequence of functors. -/
def kernelComparisonFamilySequence : ComposableArrows (J ⥤ E) 5 :=
  (Q ⋙ F.kernelComparisonSixTermFunctor G).flip

/-- Every family object evaluates to the corresponding pointwise sequence object. -/
theorem kernelComparisonFamilySequence_obj (i : Fin 6) (j : J) :
    ((F.kernelComparisonFamilySequence G Q).obj i).obj j =
      (F.kernelComparisonSixTermSequence G (Q.obj j).hom).obj i := rfl

/-- Every family arrow evaluates to the corresponding pointwise sequence arrow. -/
theorem kernelComparisonFamilySequence_map {i k : Fin 6} (h : i ⟶ k) (j : J) :
    ((F.kernelComparisonFamilySequence G Q).map h).app j =
      (F.kernelComparisonSixTermSequence G (Q.obj j).hom).map h := rfl

/-- The family retains zero adjacent composites at every object and hence globally. -/
theorem kernelComparisonFamilySequence_isComplex :
    (F.kernelComparisonFamilySequence G Q).IsComplex where
  zero i hi := by
    ext j
    exact (F.kernelComparisonSixTermSequence_exact G (Q.obj j).hom).toIsComplex.zero i hi

/-- The complete family is exact at all four interior functor objects. -/
theorem kernelComparisonFamilySequence_exact :
    (F.kernelComparisonFamilySequence G Q).Exact where
  toIsComplex := F.kernelComparisonFamilySequence_isComplex G Q
  exact i hi := by
    apply (ShortComplex.exact_iff_evaluation _).2
    intro j
    exact (F.kernelComparisonSixTermSequence_exact G (Q.obj j).hom).exact i hi

/-- The global first family map is monic because its pointwise maps are monic. -/
instance kernelComparisonFamilySequence_first_mono :
    Mono ((F.kernelComparisonFamilySequence G Q).map' 0 1) := by
  letI : ∀ j : J, Mono (((F.kernelComparisonFamilySequence G Q).map' 0 1).app j) := fun j => by
    change Mono ((F.kernelComparisonSixTermSequence G (Q.obj j).hom).map' 0 1)
    infer_instance
  exact NatTrans.mono_of_mono_app _

/-- The global last family map is epic because its pointwise maps are epic. -/
instance kernelComparisonFamilySequence_last_epi :
    Epi ((F.kernelComparisonFamilySequence G Q).map' 4 5) := by
  letI : ∀ j : J, Epi (((F.kernelComparisonFamilySequence G Q).map' 4 5).app j) := fun j => by
    change Epi ((F.kernelComparisonSixTermSequence G (Q.obj j).hom).map' 4 5)
    infer_instance
  exact NatTrans.epi_of_epi_app _

/-- The family connecting component has the same native negative sign at every object. -/
theorem kernelComparisonFamilySequence_connecting (j : J) :
    ((F.kernelComparisonFamilySequence G Q).map' 2 3).app j =
      -kernel.ι (kernelComparison (F.map (Q.obj j).hom) G) ≫
        G.map (cokernel.π (kernelComparison (Q.obj j).hom F)) := rfl

end CategoryTheory.Functor
