/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Random.LocalitySensitiveHashing.SimHash

/-!
# Tests for SimHash

The collision law gives probability `1` for a vector and itself, `0` for a vector and its
negative, and `1 / 2` for two orthogonal coordinate vectors with independent standard normal
seed coordinates. The angular and cosine sensitivity statements are instantiated at sample
cutoffs.
-/

open Cslib.Algorithms.Lean.LocalitySensitiveHashing
open MeasureTheory ProbabilityTheory Real InnerProductGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

-- A nonzero vector always gets the same bit as itself.
example {u : E} (hu : u ≠ 0) :
    (stdGaussian E).real {r | decide (0 ≤ inner ℝ u r) = decide (0 ≤ inner ℝ u r)} = 1 := by
  rw [(simHash_collision_isLocalitySensitive (E := E)).1 u u hu hu, angle_self hu]
  simp

-- A nonzero vector and its negative get the same bit only on a null set.
example {u : E} (hu : u ≠ 0) :
    (stdGaussian E).real {r | decide (0 ≤ inner ℝ u r) = decide (0 ≤ inner ℝ (-u) r)} = 0 := by
  rw [(simHash_collision_isLocalitySensitive (E := E)).1 u (-u) hu (neg_ne_zero.2 hu),
    angle_self_neg_of_ne_zero hu, div_self pi_ne_zero, sub_self]

-- Two orthogonal coordinate vectors of `ℝ²` agree with probability `1 / 2` under independent
-- standard normal seed coordinates.
example :
    (Measure.pi fun _ : Fin 2 => gaussianReal 0 1).real
        {r | decide (0 ≤ ∑ i, (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) i * r i) =
          decide (0 ≤ ∑ i, (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) i * r i)} =
      1 / 2 := by
  rw [((simHash_collision_isLocalitySensitive (E := ℝ)).2.2.2 2).1 _ _ (by simp) (by simp),
    (inner_eq_zero_iff_angle_eq_pi_div_two _ _).1
      (by simp [EuclideanSpace.inner_single_left])]
  field_simp
  ring

-- Angular sensitivity at the cutoffs `π / 4 < π / 2`.
example :
    IsLocalitySensitive (X := {u : E // u ≠ 0}) (fun u v => angle (u : E) v) (stdGaussian E)
      (fun r u => decide (0 ≤ inner ℝ (u : E) r)) (π / 4) (π / 2) (1 - π / 4 / π)
      (1 - π / 2 / π) :=
  (simHash_collision_isLocalitySensitive (E := E)).2.1 _ _ (by linarith [pi_pos])

-- Cosine sensitivity at the similarities `0 < 1 / 2`.
example :
    IsLocalitySensitive (X := {u : E // ‖u‖ = 1}) (fun u v => 1 - inner ℝ (u : E) v)
      (stdGaussian E) (fun r u => decide (0 ≤ inner ℝ (u : E) r)) (1 - 1 / 2) (1 - 0)
      (1 - arccos (1 / 2) / π) (1 - arccos 0 / π) :=
  (simHash_collision_isLocalitySensitive (E := E)).2.2.1 _ _ (by norm_num)

#print axioms simHash_collision_isLocalitySensitive
