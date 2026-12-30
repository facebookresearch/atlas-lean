/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.AdelicFinitePointNormModelsFrameIndependent
import MathlibExt.AlgebraicGeometry.AdelicFinitePointPlaceFactors

/-!
# Tests of frame independence for norm models

The general API accepts independently constructed norm results. In the rational example the
place is trivial, the extension has degree one, and the second basis is the negative of the first.
-/

open CategoryTheory AlgebraicGeometry Module
open MathlibExt.AlgebraicGeometry
open PlacewiseMetrizedLineModels AdelicSemipositiveClosures FinitePointNormLines AdelicPicardVectors
open MathlibExt.AlgebraicGeometry.AdelicFinitePointNormModels
open WantedExt.AlgebraicGeometry.AdelicFinitePointNormModels

example (K E : Type) [Field K] [Field E]
    [Algebra K E] [FiniteDimensional K E] (A : AdelicField K)
    (X : Over (Spec (.of K))) (G : GroundBase (K := K))
    (M : LineObject (A := A) (X := X) G) (x : ClosedPoint (K := K) (E := E) X)
    (D : PlaceFactors (E := E) A) (b c : Basis Unit E (pointFibre M.line x.map))
    (N : NormResult D x G M b) (P : NormResult D x G M c) :
    vectorHeight D x G M b N = vectorHeight D x G M c P :=
  frameIndependent K E A X G M x D b c N P

private noncomputable def rationalPlace : AdelicField ℚ := by
  classical
  let w : AbsoluteValue ℚ ℝ := .trivial
  let n := w.toNormedField
  have hn (a : ℚ) (ha : a ≠ 0) : ‖a‖ = 1 := AbsoluteValue.trivial_apply ha
  let discrete : DiscreteTopology ℚ := NormedField.discreteTopology_of_bddAbove_range_norm (by
    refine ⟨1, ?_⟩
    rintro _ ⟨a, rfl⟩
    by_cases ha : a = 0
    · simp [ha]
    · exact (hn _ ha).le)
  let complete : CompleteSpace ℚ :=
    IsLeftUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace ℚ
  exact {
    places := Unit
    completion := fun _ ↦ ℚ
    embedding := fun _ ↦ RingHom.id ℚ
    dense := fun _ ↦ denseRange_id
    measure := MeasureTheory.Measure.dirac ()
    nonzero_measure := by simp
    integrable := fun a ha ↦ by
      simp only [RingHom.id_apply, hn a ha, Real.log_one]
      exact MeasureTheory.integrable_const 0
    product_formula := fun a ha ↦ by simp [hn a ha] }

private noncomputable def rationalPoint : ClosedPoint (K := ℚ) (E := ℚ) (fieldPoint (K := ℚ)
    (E := ℚ)) where
  map := 𝟙 _
  closed := inferInstanceAs (IsClosedImmersion (𝟙 (Spec (.of ℚ))))

example (M : LineObject (A := rationalPlace) (X := fieldPoint (K := ℚ) (E := ℚ)) .integers)
    (b : Basis Unit ℚ (pointFibre M.line rationalPoint.map))
    (N : NormResult (placeFactors ℚ ℚ rationalPlace) rationalPoint .integers M b)
    (P : NormResult (placeFactors ℚ ℚ rationalPlace) rationalPoint .integers M
      (b.unitsSMul fun _ ↦ (-1 : ℚˣ))) :
    lineClass N.asObject = lineClass P.asObject := by
  simpa only [vectorHeight, Module.finrank_self, Nat.cast_one, inv_one, one_smul] using
    frameIndependent ℚ ℚ rationalPlace _ .integers M rationalPoint _ b _ N P
