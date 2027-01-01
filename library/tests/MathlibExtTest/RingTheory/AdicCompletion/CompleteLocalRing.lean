/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.AdicCompletion.CompleteLocalRing
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

open IsLocalRing

-- The inverse limit includes degree zero, whose quotient by the unit ideal is trivial.
example (R : Type*) [CommRing R] [IsLocalRing R] :
    IsLocalRing.IsComplete R ↔ Function.Bijective (algebraMap R (AdicCompletion (maximalIdeal R) R)) :=
  AdicCompletion.of_bijective_iff.symm

example (K : Type*) [Field K] : IsLocalRing.IsComplete K := by
  unfold IsLocalRing.IsComplete
  rw [maximalIdeal_eq_bot]
  infer_instance
