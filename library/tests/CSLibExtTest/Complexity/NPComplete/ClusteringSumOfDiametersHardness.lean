/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ClusteringSumOfDiametersHardness
import CSLibExt.Computability.Complexity.DenseToBinary
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.FinCases

/-!
# Tests for the SAT reduction to CLUSTERING with the sum of cluster diameters

Covers degenerate inputs (empty point set, zero parameters, nonzero diagonal, non-square matrix,
empty bitstring), small 3-colorable and non-3-colorable distance matrices with `K = 3` and `B = 3`,
and the reduction on satisfiable, unsatisfiable, and malformed SAT encodings.
-/

namespace CSLibExtTest.Complexity.NPComplete.ClusteringSumOfDiametersHardness

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.Clustering (ClusteringInstance)
open MetaMathlibExt.Complexity.NPComplete.ClusteringSumOfDiameters
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

example : Cslib.Complexity.PolyManyOneRed satDec clusteringSumOfDiametersDec :=
  satDec_polyManyOneRed_clusteringSumOfDiameters

-- Degenerate encodings and malformed instances.
example : clusteringSumOfDiametersDec [] = false := rfl

example : clusteringSumOfDiametersDec (bitEncode (([], 1, 1) : ClusteringInstance)) = false := by
  simp only [clusteringSumOfDiametersDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, c, hc, _⟩
  obtain ⟨x, _⟩ := hc 0
  exact Fin.elim0 x

example : clusteringSumOfDiametersDec (bitEncode (([[0]], 0, 1) : ClusteringInstance)) = false := by
  simp [clusteringSumOfDiametersDec, Clustering.WellFormed]

example : clusteringSumOfDiametersDec (bitEncode (([[0]], 1, 0) : ClusteringInstance)) = false := by
  simp [clusteringSumOfDiametersDec, Clustering.WellFormed]

example : clusteringSumOfDiametersDec (bitEncode (([[1]], 1, 1) : ClusteringInstance)) = false := by
  simp only [clusteringSumOfDiametersDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨h, _⟩
  exact absurd (h.2.2.1 0 (by decide)) (by decide)

example : clusteringSumOfDiametersDec (bitEncode (([[0, 1], [1]], 1, 2) : ClusteringInstance)) =
    false := by
  simp only [clusteringSumOfDiametersDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨h, _⟩
  exact absurd (h.1 [1] (by decide)) (by decide)

-- K₃ distance matrix (3-colorable): three singletons give diameter sum 0 ≤ 3.
private def k3Inst : ClusteringInstance :=
  ([[0, 4, 4], [4, 0, 4], [4, 4, 0]], 3, 3)

example : clusteringSumOfDiametersDec (bitEncode k3Inst) = true := by
  simp only [clusteringSumOfDiametersDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold Clustering.WellFormed Clustering.distance k3Inst; decide,
    id, Function.surjective_id, by decide⟩

-- K₄ minus edge {2, 3} (3-colorable): {0}, {1}, {2, 3} give diameter sum 0 + 0 + 1 = 1 ≤ 3.
private def diamondInst : ClusteringInstance :=
  ([[0, 4, 4, 4], [4, 0, 4, 4], [4, 4, 0, 1], [4, 4, 1, 0]], 3, 3)

example : clusteringSumOfDiametersDec (bitEncode diamondInst) = true := by
  simp only [clusteringSumOfDiametersDec, bitDecode_bitEncode, decide_eq_true_eq]
  let c : Fin diamondInst.1.length → Fin diamondInst.2.1 := fun x =>
    match x.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨2, by decide⟩
  refine ⟨by unfold Clustering.WellFormed Clustering.distance diamondInst; decide, c, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact ⟨⟨0, by decide⟩, rfl⟩
    · exact ⟨⟨1, by decide⟩, rfl⟩
    · exact ⟨⟨2, by decide⟩, rfl⟩
  · decide

-- K₄ distance matrix (not 3-colorable): any 3-clustering puts two distinct points together,
-- forcing a cluster of diameter 4 > 3.
private def k4Inst : ClusteringInstance :=
  ([[0, 4, 4, 4], [4, 0, 4, 4], [4, 4, 0, 4], [4, 4, 4, 0]], 3, 3)

example : clusteringSumOfDiametersDec (bitEncode k4Inst) = false := by
  simp only [clusteringSumOfDiametersDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, c, _, hsum⟩
  obtain ⟨u, _, v, _, huv, hcv⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.univ) (t := Finset.univ) (f := c)
      (by decide) (fun _ _ => Finset.mem_univ _)
  let j := c u
  let S : Finset (Fin k4Inst.1.length) := Finset.univ.filter fun z => c z = j
  have hu : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩
  have hv : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hcv.symm⟩
  have hdist : Clustering.distance k4Inst u v = 4 := by
    fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv | decide
  have h1 : Clustering.distance k4Inst u v ≤ diameter k4Inst S := by
    unfold diameter
    exact le_trans
      (Finset.le_sup (f := fun z : Fin k4Inst.1.length => Clustering.distance k4Inst u z) hv)
      (Finset.le_sup (f := fun w : Fin k4Inst.1.length =>
        S.sup fun z => Clustering.distance k4Inst w z) hu)
  have h2 : diameter k4Inst S ≤
      ∑ k : Fin k4Inst.2.1, diameter k4Inst (Finset.univ.filter fun z => c z = k) :=
    Finset.single_le_sum (f := fun k : Fin k4Inst.2.1 =>
      diameter k4Inst (Finset.univ.filter fun z => c z = k))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  change ∑ k : Fin k4Inst.2.1, diameter k4Inst (Finset.univ.filter fun z => c z = k) ≤ 3 at hsum
  omega

-- The reduction preserves satisfiable, unsatisfiable, and malformed SAT inputs.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    clusteringSumOfDiametersDec (f (encodeCNF [[(0, true)]])) = true ∧
    clusteringSumOfDiametersDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    clusteringSumOfDiametersDec (f []) = false ∧
    clusteringSumOfDiametersDec (f [true, true]) = false := by
  obtain ⟨f, hf, hred⟩ := satDec_polyManyOneRed_clusteringSumOfDiameters
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
  · rw [← hred, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← hred, Bool.eq_false_iff]
    intro h
    obtain ⟨v, hv⟩ := (satDec_encodeCNF _).mp h
    have h1 := hv [(0, true)] (by simp)
    have h2 := hv [(0, false)] (by simp)
    simp at h1 h2
    cases h0 : v 0 <;> simp [h0] at h1 h2
  · rw [← hred]
    exact satDec_of_decodeCNF_eq_none rfl
  · rw [← hred]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.ClusteringSumOfDiametersHardness
