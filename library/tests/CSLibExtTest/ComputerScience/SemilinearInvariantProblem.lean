/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.SemilinearInvariantProblem
import Mathlib.RingTheory.Algebraic.Basic

/-!
# Tests for semilinear invariants
-/

open Cslib.SemilinearInvariant Matrix

-- The empty union and the empty intersection still differ in dimension zero.
example : IsBooleanSemilinear (∅ : Set (Fin 0 → ℝ)) :=
  (isSemilinear_iff_isBooleanSemilinear_and_not_isReach.1 0 _).mp ⟨[], by simp, by simp⟩

example : IsBooleanSemilinear (Set.univ : Set (Fin 0 → ℝ)) :=
  (isSemilinear_iff_isBooleanSemilinear_and_not_isReach.1 0 _).mp ⟨[[]], by simp, by simp⟩

-- Intersect a closed ray with the complement of its open ray to keep just the endpoint.
example : IsSemilinear {z : Fin 1 → ℝ | z 0 = 1} := by
  let ray (strict : Bool) : HalfSpace 1 := ⟨fun _ ↦ 1, 1, strict⟩
  have alg (s : Bool) : (ray s).HasAlgebraicCoeffs :=
    ⟨fun _ ↦ isAlgebraic_one, isAlgebraic_one⟩
  apply (isSemilinear_iff_isBooleanSemilinear_and_not_isReach.1 1 _).mpr
  refine ⟨.and (.atom (ray false)) (.not (.atom (ray true))), ⟨alg false, alg true⟩, ?_⟩
  ext z
  simp [LinFormula.solutions, HalfSpace.carrier, ray, dotProduct]
  exact le_antisymm_iff.trans and_comm

-- Apply generator j first, then generator i; the matrices need not commute.
example {d k : ℕ} (P : Instance d k) (i j : Fin k) (hit : P.A i *ᵥ P.A j *ᵥ P.x = P.y) :
    ¬ HasSeparatingInvariant P := by
  intro hI
  apply isSemilinear_iff_isBooleanSemilinear_and_not_isReach.2 d k P hI
  exact ⟨P.A i * P.A j, mul_mem (Subsemigroup.subset_closure ⟨i, rfl⟩)
    (Subsemigroup.subset_closure ⟨j, rfl⟩), by simpa only [mulVec_mulVec] using hit⟩
