/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.TotalDegree

/-!
# Tests for the additivity of the mixed degree

Integral schemes have multiplicity one at their generic point. The edge cases of the additivity are
dimension zero and the empty scheme. The mixed degree does not depend on the presentations that
define it.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

open CoherentCurveLinearSeries SchemeComponentIntersectionModels ModelIntersectionDegrees
open RelativeDeterminantPairings
open WantedExt.AlgebraicGeometry.SchemeComponentIntersectionModels

universe u

-- An integral scheme has multiplicity one at its generic point.
example {X : Scheme.{u}} [IsIntegral X] {V : X.Opens} (hV : IsAffineOpen V)
    (hη : genericPoint X ∈ V) : mult (⟨genericPoint X, hη⟩ : V) (structureModule X) = 1 := by
  have h : Set.range (𝟙 X : X ⟶ X) = closure {genericPoint X} :=
    (Set.range_eq_univ.2 fun x ↦ ⟨x, rfl⟩).trans (genericPoint_spec X).symm
  rw [← mult_closure hV ⟨genericPoint X, hη⟩ (𝟙 X) h]
  exact mult_congr _ ((Scheme.Modules.pushforwardId X).symm.app _)

section Difference

variable {X : Scheme.{u}} {K : Type u} [Field K] (f : X ⟶ Spec (.of K))

open MonoidalCategory in
-- In one variable, the mixed difference is the difference of two Euler characteristics.
example (L : Fin 1 → X.Modules) (F : X.Modules) : mix f 1 L F = chi f (L 0 ⊗ F) - chi f F := rfl

end Difference

-- In dimension zero, the Euler characteristic is the sum over the points of the length of the local
-- ring times the Euler characteristic of the reduced point.
example {X : Scheme.{0}} {K : Type} [Field K] (f : X ⟶ Spec (.of K)) [IsProper f]
    (hd : IsPureRelativeDimension f 0) (S : ComponentSources X) :
    letI := S.finite
    chi f (structureModule X) = ∑ C : Component X,
      ((componentLength (S.frame C)).toNat : ℤ) * chi f (compSheaf (S.frame C)) :=
  mix_structureModule f 0 hd ![] (fun j ↦ j.elim0) S

section TotalDegree

variable [FourierMukai.HasDerivedPullbacks.{0}] [FourierMukai.HasDerivedPushforwards.{0}]
  [∀ R : CommRingCat.{0}, PreservesFiniteLimits (tilde.functor R)]
  {K : Type} [Field K] {X : Over (Spec (.of K))} {d : ℕ} {L : Fin d → X.left.Modules}

-- The empty scheme has no components, so its mixed degrees are zero.
example [IsEmpty X.left] (D : DegreeData X d L) (S : ComponentIntersectionSources X d L) :
    mixedDegree D = 0 := by
  rw [← totalDegree K X d L D S]
  let _ := S.components.finite
  refine Finset.sum_eq_zero fun C _ ↦ ?_
  obtain ⟨x, -⟩ := C.2.1.1
  exact isEmptyElim x

-- The mixed degree does not depend on the presentations of the direct images.
example (D D' : DegreeData X d L) (S : ComponentIntersectionSources X d L) :
    mixedDegree D = mixedDegree D' :=
  (totalDegree K X d L D S).symm.trans (totalDegree K X d L D' S)

end TotalDegree

end MathlibExt.AlgebraicGeometry.ModulesCohomology
