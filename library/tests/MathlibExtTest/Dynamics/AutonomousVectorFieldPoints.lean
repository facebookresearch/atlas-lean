/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.AutonomousVectorFieldPoints
import MathlibExt.Dynamics.PoincareBendixson

/-! # Tests for fixed and regular points of an autonomous vector field -/

open MathlibExt.Dynamics.AutonomousVectorField

namespace MathlibExtTest.Dynamics.AutonomousVectorFieldPoints

variable {n : ℕ}

-- A point of `M` is regular exactly when the field does not vanish there.
example (M : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (p : M) :
    IsRegularPoint M f p ↔ f p ≠ 0 :=
  Iff.rfl

-- Every point of `M` is either fixed or regular, and not both.
example (M : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (p : M) :
    (IsFixedPoint M f p ∨ IsRegularPoint M f p) ∧
      ¬ (IsFixedPoint M f p ∧ IsRegularPoint M f p) :=
  ⟨em _, fun h ↦ h.2 h.1⟩

-- For the zero field every point is fixed.
example (M : Set (EuclideanSpace ℝ (Fin n))) (p : M) : IsFixedPoint M (fun _ ↦ 0) p :=
  rfl

-- For the identity field on the whole space, the origin is the only fixed point.
example (p : (Set.univ : Set (EuclideanSpace ℝ (Fin n)))) :
    IsFixedPoint Set.univ id p ↔ (p : EuclideanSpace ℝ (Fin n)) = 0 :=
  Iff.rfl

-- Only the values of the field on `M` matter.
example (M : Set (EuclideanSpace ℝ (Fin n)))
    (f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hfg : Set.EqOn f g M)
    (p : M) : IsFixedPoint M f p ↔ IsFixedPoint M g p := by
  simp only [IsFixedPoint, hfg p.2]

-- On the plane of the Poincaré–Bendixson theorem, the field `(x, y) ↦ (-y, x)` has the origin as
-- a fixed point, and every other point is regular.
open MathlibExt.Dynamics.PoincareBendixsonWanted.Dynamics in
example (p : (Set.univ : Set Plane)) :
    let F : Plane → Plane := fun x ↦ !₂[-x 1, x 0]
    IsFixedPoint Set.univ F p ↔ (p : Plane) = 0 := by
  intro F
  constructor
  · intro h
    have h0 := congrArg (· 0) h
    have h1 := congrArg (· 1) h
    simp only [F, PiLp.zero_apply] at h0 h1
    ext i
    fin_cases i
    · simpa using h1
    · simpa using h0
  · intro h
    simp only [IsFixedPoint, F, h]
    ext i
    fin_cases i <;> simp

end MathlibExtTest.Dynamics.AutonomousVectorFieldPoints
