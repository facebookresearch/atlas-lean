/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.ComputerScience.MachineLearning.SplitSampleKLPE
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Split-sample K-LPE score: tests

* The radius of the test point is the `K`-th smallest of all its distances to the second block.
* With `m = K = 1` the score is `2` or `0`: the divisor is `m`, not `m + 1`. On the unit interval,
  with `0` and `1 / 2` in the first block and `1` in the second, it is `0` at `0` and `2` at
  `1 / 2`.
* Boundary values: every indicator is `1` for `K > m`, and the score is `0` for `m = 0`.
-/

namespace DomainsTest.ComputerScience.MachineLearning.SplitSampleKLPE

open Domains.ComputerScience.MachineLearning
open Cslib.MachineLearning.PACLearning (NearestNeighborCube)
open Domains.Biology.CancerGenomics.TemporalProgressionDistance (knnDistance)

/-- The radius of the test point `η`: adding `η` to the second block and leaving its own index out
gives the distances from `η` to all points of the block. -/
example {d m : ℕ} (K : ℕ) (S : Fin m → NearestNeighborCube d) (η : NearestNeighborCube d) :
    knnDistance (Fin.cons η S : Fin (m + 1) → NearestNeighborCube d) K 0 =
      ((Finset.univ.val.map fun j => dist η (S j)).sort).getD (K - 1) 0 := by
  have h : (Finset.univ.erase (0 : Fin (m + 1))).val.map
      (fun y => dist ((Fin.cons η S : Fin (m + 1) → NearestNeighborCube d) 0)
        ((Fin.cons η S : Fin (m + 1) → NearestNeighborCube d) y)) =
      Finset.univ.val.map fun j => dist η (S j) := by
    rw [Fin.univ_succ, Finset.erase_cons, Finset.map_val, Multiset.map_map]
    rfl
  rw [knnDistance, h]

/-- The nearest-neighbour distance in a family of two points. -/
theorem knnDistance_two {E : Type*} [PseudoMetricSpace E] (T : Fin (1 + 1) → E)
    {i j : Fin (1 + 1)} (h : i ≠ j) : knnDistance T 1 i = dist (T i) (T j) := by
  have e : ∀ i j : Fin (1 + 1), i ≠ j → Finset.univ.erase i = {j} := by decide
  simp [knnDistance, e i j h]

/-- With `m = K = 1` both indicators compare the distance from `η` to `x₂` with the distance between
`x₀` and `x₁`, so the score is `2` or `0`. -/
theorem score_one {d : ℕ} (x : Fin (2 * 1 + 1) → NearestNeighborCube d)
    (η : NearestNeighborCube d) :
    splitSampleKLPEScore 1 x η = if dist η (x 2) ≤ dist (x 0) (x 1) then 2 else 0 := by
  have h (T : Fin (1 + 1) → NearestNeighborCube d) (i : Fin 2) :
      knnDistance T 1 i = dist (T 0) (T 1) := by
    fin_cases i
    · exact knnDistance_two T (by decide)
    · exact (knnDistance_two T (by decide)).trans (dist_comm _ _)
  simp only [splitSampleKLPEScore, h]
  change (∑ _i : Fin 2, if dist η (x 2) ≤ dist (x 0) (x 1) then (1 : ℝ) else 0) / ((1 : ℕ) : ℝ) = _
  split_ifs <;> simp

/-- The point `t` of the unit interval, as a point of the cube of dimension one. -/
noncomputable def pt (t : unitInterval) : NearestNeighborCube 1 :=
  ⟨EuclideanSpace.single 0 t, fun i _ => by simp [Fin.eq_zero i]⟩

theorem dist_pt (s t : unitInterval) : dist (pt s) (pt t) = |(s : ℝ) - t| := by
  rw [Subtype.dist_eq, EuclideanSpace.dist_eq]
  simp [pt, Real.dist_eq, Real.sqrt_sq_eq_abs]

/-- The point `1 / 2` of the unit interval. -/
noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- At `0` the radius in the second block is `1`, above the two radii `1 / 2` of the first block. -/
example : splitSampleKLPEScore (m := 1) 1 ![pt 0, pt half, pt 1] (pt 0) = 0 := by
  rw [score_one, ite_eq_right]
  change ¬ dist (pt 0) (pt 1) ≤ dist (pt 0) (pt half)
  rw [dist_pt, dist_pt]
  norm_num [half, abs_of_pos]

/-- At `1 / 2` all three radii are `1 / 2`, and a tie counts: both indicators are `1`. -/
example : splitSampleKLPEScore (m := 1) 1 ![pt 0, pt half, pt 1] (pt half) = 2 := by
  rw [score_one, ite_eq_left]
  change dist (pt half) (pt 1) ≤ dist (pt 0) (pt half)
  rw [dist_pt, dist_pt]
  norm_num [half, abs_of_pos]

/-- For `K > m` every radius is `0`, so all `m + 1` indicators are `1`. -/
example {d m : ℕ} (K : ℕ) (hK : m < K) (x : Fin (2 * m + 1) → NearestNeighborCube d)
    (η : NearestNeighborCube d) : splitSampleKLPEScore K x η = (m + 1) / m := by
  have h (T : Fin (m + 1) → NearestNeighborCube d) (i : Fin (m + 1)) : knnDistance T K i = 0 := by
    rw [knnDistance, List.getD_eq_getElem?_getD, List.getElem?_eq_none, Option.getD_none]
    simp
    omega
  simp [splitSampleKLPEScore, h]

/-- For `m = 0` the score is `0`. -/
example {d : ℕ} (K : ℕ) (x : Fin (2 * 0 + 1) → NearestNeighborCube d) (η : NearestNeighborCube d) :
    splitSampleKLPEScore K x η = 0 := by
  simp [splitSampleKLPEScore]

end DomainsTest.ComputerScience.MachineLearning.SplitSampleKLPE
