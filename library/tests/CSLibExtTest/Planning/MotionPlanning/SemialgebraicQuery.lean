/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Planning.MotionPlanning.SemialgebraicQuery

namespace CSLibExtTest.Planning.MotionPlanning

open Cslib.Planning.MotionPlanning
open MvPolynomial (X)

-- The half-plane x ≥ 0 slides to x ≥ q, with q ≥ 0. The obstacle x ≤ 0 is touched
-- precisely when q = 0. In particular, boundary contact cannot be discarded.
private noncomputable def slidingHalfPlane : SemialgebraicQuery where
  d := 2
  dimension := Or.inl rfl
  obstacles := {{X 0}}
  m := 1
  part _ := {{-X 0}}
  forbidden := ⊥
  n := 1
  admissible := .atom (X 0) .ge
  rotation _ _ := 1
  translation _ q _ := q.val 0
  -- Equality detects collision only on the admissible half-line.
  collision := .atom (X 0) .eq
  describes := by
    intro q
    have hq := q.property
    simp [RationalPolynomialPredicate.eval] at hq
    simp [linkObstacles, cObs, solidRegion, Set.Nonempty, RationalPolynomialPredicate.eval]
    constructor
    · rintro ⟨x, hqx, hx⟩
      exact le_antisymm (hqx.trans hx) hq
    · intro h
      exact ⟨0, h.le, le_rfl⟩
  qI := ⟨fun _ => 1, by simp [RationalPolynomialPredicate.eval]⟩
  qG := ⟨fun _ => 1, by simp [RationalPolynomialPredicate.eval]⟩
  qI_free := by simp [RationalPolynomialPredicate.eval]
  qG_free := by simp [RationalPolynomialPredicate.eval]

-- Coincident free endpoints admit the constant path.
example : slidingHalfPlane.Solvable :=
  ⟨Path.refl slidingHalfPlane.qI, fun _ => slidingHalfPlane.qI_free⟩

-- With no external obstacles, the same two coincident parts can be blocked or free.
example (G : SimpleGraph (Fin 2)) :
    () ∈ linkObstacles (fun _ _ => {(0 : Fin 3 → ℝ)}) ∅ G ↔ ∃ i j, G.Adj i j := by
  simp [linkObstacles, cObs_empty]

end CSLibExtTest.Planning.MotionPlanning
