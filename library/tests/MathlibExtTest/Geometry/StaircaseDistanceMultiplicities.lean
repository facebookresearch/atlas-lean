/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.StaircaseDistanceMultiplicities

/-!
# Counterexamples beyond any prescribed threshold

Recover the existential form of the refutation using only its public interface.
-/

open MathlibExt.Geometry.StaircaseDistanceMultiplicitiesErdosProblem958Wanted

example (N : ℕ) : ∃ A : Finset (EuclideanSpace ℝ (Fin 2)), N ≤ A.card ∧
    (distanceSet A).card = A.card - 1 ∧
    (distanceSet A).image (distanceMultiplicity A) = Finset.Icc 1 (A.card - 1) ∧
    ¬ IsEquallySpacedOnLine A ∧ ¬ IsEquallySpacedOnArc A := by
  classical
  by_contra hn
  apply staircaseMultiplicitiesForceEquallySpaced_refuted
  refine ⟨N, fun A hN hcard hmult => ?_⟩
  by_contra h
  exact hn ⟨A, hN, hcard, hmult, fun hl => h (Or.inl hl), fun ha => h (Or.inr ha)⟩
