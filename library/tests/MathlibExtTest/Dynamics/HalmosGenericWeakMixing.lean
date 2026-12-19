/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.HalmosGenericWeakMixing
public import MathlibExt.Dynamics.Ergodic.BernoulliShiftTwoSided

import Mathlib.Tactic

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Dynamics.HalmosGenericWeakMixingWanted.Dynamics.HalmosGenericWeakMixingProblem
open MathlibExt.Dynamics.Ergodic.Mixing MathlibExt.Dynamics.Ergodic.BernoulliShift

namespace MathlibExtTest.Dynamics.HalmosGenericWeakMixing

-- The two-sided shift reads the sequence from the next position, also at negative indices.
example : twoSidedShift^[3] (fun n : ℤ => n) (-2) = 1 := by
  rw [twoSidedShift_iterate_apply]
  norm_num

-- The fair coin-tossing two-sided shift is mixing.
example : IsMixing twoSidedShift
    (Measure.infinitePi fun _ : ℤ => uniformOn (Set.univ : Set Bool)) :=
  isMixing_twoSidedShift _

-- Two Gaussian laws on the line are isomorphic as measure spaces.
example : ∃ Φ : ℝ ≃ᵐ ℝ, MeasurePreserving Φ (gaussianReal 0 1) (gaussianReal 5 2) := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have : NullSingletonClass (gaussianReal 5 2) := nullSingletonClass_gaussianReal two_ne_zero
  exact MathlibExt.StandardProbabilitySpace.exists_measurableEquiv _ _

-- Halmos's theorem applies to the standard Gaussian law on the line.
example : ∃ G : Set (Automorphism (gaussianReal 0 1)), IsGδ G ∧ Dense G ∧
    ∀ T ∈ G, IsWeaklyMixing (gaussianReal 0 1) T := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  exact (generic_weakly_mixing (gaussianReal 0 1)).1

-- A conjugate of a weakly mixing automorphism is weakly mixing, hence ergodic.
example {X : Type*} [MeasurableSpace X] {m : Measure X} [IsProbabilityMeasure m]
    (R T : Automorphism m) (hT : IsWeaklyMixing m T) :
    Ergodic ((Automorphism.conj R T).toEquiv : X → X) m :=
  (hT.conj R).ergodic

end MathlibExtTest.Dynamics.HalmosGenericWeakMixing
