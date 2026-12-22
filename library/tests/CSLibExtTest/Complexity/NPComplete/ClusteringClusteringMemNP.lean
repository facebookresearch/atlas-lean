/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ClusteringClusteringMemNP

/-!
# CLUSTERING NP membership tests

The tests use three points, two close and one far away. Two parts at bound `1` suffice; one part
does not, and four parts cannot all be nonempty. Malformed matrices and an undecodable bitstring
are rejected. The verifier promised by `clustering_mem_NP` accepts a short certificate for the
yes-instance and rejects every short certificate for the no-instance.
-/

namespace CSLibExtTest.Complexity.NPComplete.ClusteringClusteringMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.Clustering

/-- Points `0` and `1` are at distance `1`; point `2` is at distance `5` from both. -/
private abbrev points : List (List ℕ) := [[0, 1, 5], [1, 0, 5], [5, 5, 0]]

private theorem points_square : ∀ row ∈ points, row.length = points.length := by decide

private theorem points_symm : ∀ x < points.length, ∀ y < points.length,
    distance (points, 0, 0) x y = distance (points, 0, 0) y x := by decide

private theorem points_diag : ∀ x < points.length, distance (points, 0, 0) x x = 0 := by decide

private theorem points_wellFormed (K B : ℕ) (hK : 0 < K) (hB : 0 < B) :
    WellFormed (points, K, B) :=
  ⟨points_square, points_symm, points_diag, hK, hB⟩

private theorem two_parts_yes :
    clusteringDec (bitEncode ((points, 2, 1) : ClusteringInstance)) = true := by
  classical
  simp only [clusteringDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨points_wellFormed 2 1 (by decide) (by decide), fun x : Fin 3 => if (x : ℕ) = 2 then (1 : Fin 2) else 0,
    by decide, by decide⟩

private theorem one_part_no : ¬ ClusteringFeasible (points, 1, 1) := by
  rintro ⟨c, -, hc⟩
  have h := hc ⟨0, by decide⟩ ⟨2, by decide⟩ (by
    apply Fin.ext
    have h0 := (c ⟨0, by decide⟩).isLt
    have h2 := (c ⟨2, by decide⟩).isLt
    change _ < 1 at h0 h2
    omega)
  revert h
  decide

private theorem one_part_rejected :
    clusteringDec (bitEncode ((points, 1, 1) : ClusteringInstance)) = false := by
  classical
  simp [clusteringDec, one_part_no]

private theorem four_parts_no : ¬ ClusteringFeasible (points, 4, 10) := by
  rintro ⟨c, hs, -⟩
  have h := Fintype.card_le_of_surjective c hs
  simp at h

example : clusteringDec (bitEncode ((points, 4, 10) : ClusteringInstance)) = false := by
  classical
  simp [clusteringDec, four_parts_no]

/-- With a large bound a single part holds every point. -/
example : clusteringDec (bitEncode ((points, 1, 5) : ClusteringInstance)) = true := by
  classical
  simp only [clusteringDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨points_wellFormed 1 5 (by decide) (by decide), fun _ => 0, ?_, by decide⟩
  intro k
  exact ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩

private theorem malformed_rejected (i : ClusteringInstance) (h : ¬ WellFormed i) :
    clusteringDec (bitEncode i) = false := by
  classical
  simp [clusteringDec, h]

/-- An asymmetric matrix is malformed. -/
example : clusteringDec (bitEncode (([[0, 1], [2, 0]], 1, 3) : ClusteringInstance)) = false :=
  malformed_rejected _ fun h => absurd (h.2.1 0 (by decide) 1 (by decide)) (by decide)

/-- A nonzero diagonal entry is malformed. -/
example : clusteringDec (bitEncode (([[1, 1], [1, 0]], 1, 3) : ClusteringInstance)) = false :=
  malformed_rejected _ fun h => absurd (h.2.2.1 0 (by decide)) (by decide)

/-- A ragged matrix is malformed. -/
example : clusteringDec (bitEncode (([[0, 1], [1]], 1, 3) : ClusteringInstance)) = false :=
  malformed_rejected _ fun h => absurd (h.1 [1] (by simp)) (by decide)

/-- The bound `B = 0` is malformed. -/
example : clusteringDec (bitEncode ((points, 2, 0) : ClusteringInstance)) = false :=
  malformed_rejected _ fun h => absurd h.2.2.2.2 (by decide)

example : clusteringDec [] = false := by
  have hd : bitDecode (α := ClusteringInstance) [] = none := rfl
  simp [clusteringDec, hd]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval
      (bitEncode ((points, 2, 1) : ClusteringInstance)).length ∧
      R (bitEncode ((points, 2, 1) : ClusteringInstance), w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval
      (bitEncode ((points, 1, 1) : ClusteringInstance)).length →
      R (bitEncode ((points, 1, 1) : ClusteringInstance), w) = false) := by
  obtain ⟨p, R, hR, h⟩ := clustering_mem_NP
  refine ⟨p, R, hR, (h _).mp two_parts_yes, fun w hw => ?_⟩
  cases hr : R (bitEncode ((points, 1, 1) : ClusteringInstance), w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [one_part_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.ClusteringClusteringMemNP
