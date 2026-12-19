/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Quantum.EinsteinPodolskyRosen

/-! # Checks for the position–momentum EPR argument -/

open Quantum.EPR SchwartzMap TemperedDistribution FourierTransform

open QuantumMechanics.OneDimension in
-- The unsteered momentum bra is Physlib's positive-labelled functional on test functions,
-- while applying EPR momentum to Bob's distribution has the opposite sign and divides by h.
example (p : ℝ) (f : 𝓢(ℝ, ℂ)) :
    (Constants.h : ℝ) * momentum (Setting.momentum.bra p) f =
      -HilbertSpace.planewaveFunctional p (momentumOperatorSchwartz f) :=
  momentum_apply_eq_neg_transpose _ _

open QuantumMechanics.OneDimension in
example (x d : ℝ) (f : 𝓢(ℝ, ℂ)) :
    position (steer d (Setting.position.bra x)) f =
      HilbertSpace.positionState (x + d) (positionOperatorSchwartz f) := by
  rw [bra_position_eq_delta, steer_delta, position_apply_eq_transpose]
  rfl

-- At a nonzero displacement, neither the sign nor the offset is interchangeable.
example : Setting.position.observable.HasEigenvector (5 : ℂ) (steer 2 (delta (3 : ℝ))) := by
  convert conditional_prediction 2 .position 3 using 1 <;>
    norm_num [Setting.prediction, bra_position_eq_delta]

example : Setting.momentum.observable.HasEigenvector (-3 : ℂ)
    (steer 2 (𝓕 (delta (3 : ℝ)))) := by
  simpa [bra_momentum_eq_fourier_delta, Setting.prediction] using
    conditional_prediction 2 .momentum 3

-- Without locality each context can admit its *own* complete description of the selected quantity.
-- The same choice-dependent element predicate satisfies the reality premise in both contexts.
example (d : ℝ) :
    (∀ s : Setting, (∀ a : ℝ, s.observable.HasEigenvector (s.prediction d a : ℂ)
      (steer d (s.bra a))) → s = s) ∧
    ∀ r : Setting, ∃ T, Represents (fun r s : Setting ↦ r = s) r T := by
  refine ⟨fun _ _ ↦ rfl, fun r ↦ ⟨steer d (r.bra 0), ?_⟩⟩
  rintro _ rfl
  exact ⟨r.prediction d 0, conditional_prediction d r 0⟩

-- Reality is independent of locality: on a single unchanged situation, if no quantity counts
-- as an element of reality, any nonzero conditional wave function represents all such elements.
example : Represents (fun _ : Unit ↦ fun _ ↦ False) () (delta (0 : ℝ)) :=
  fun _ h ↦ h.elim

-- The zero distribution solves the homogeneous eigen-equations but is not a wave function.
example (q : ℝ) : ¬ Setting.position.observable.HasEigenvector (q : ℂ) 0 :=
  fun h ↦ h.2 rfl
