/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ClusteringSumOfDistancesSatDecPolyManyOneRedClusteringSumOfDistances
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the SAT reduction to CLUSTERING with summed distances -/

namespace CSLibExtTest.Complexity.NPComplete.ClusteringSumOfDistances

open Cslib.CookLevin (CNF encodeCNF satDec)
open Cslib.Complexity (IsPolyTime)
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF)
open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode bitDecode_bitEncode)
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.ClusteringSumOfDistances

private def satisfiable : CNF := [[(0, true)], [(1, false), (0, false)]]

private def contradictory : CNF := [[(0, true)], [(0, false)]]

example : ∃ reduce : List Bool → List Bool, IsPolyTime reduce ∧
    clusteringSumOfDistancesDec (reduce (encodeCNF satisfiable)) = true ∧
    clusteringSumOfDistancesDec (reduce (encodeCNF contradictory)) = false ∧
    clusteringSumOfDistancesDec (reduce []) = false := by
  obtain ⟨reduce, htime, hcorrect⟩ := satDec_polyManyOneRed_clusteringSumOfDistances
  refine ⟨reduce, htime, ?_, ?_, ?_⟩
  · rw [← hcorrect, satDec_encodeCNF]
    refine ⟨fun n => n == 0, ?_⟩
    intro c hc
    simp only [satisfiable, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨0, true, by simp⟩
    · exact ⟨1, false, by simp⟩
  · rw [← hcorrect, Bool.eq_false_iff, Ne, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have ht := hv [(0, true)] (by simp [contradictory])
    have hf := hv [(0, false)] (by simp [contradictory])
    have ht' : v 0 = true := by simpa using ht
    have hf' : v 0 = false := by simpa using hf
    exact Bool.noConfusion (ht'.symm.trans hf')
  · rw [← hcorrect]
    have hn : [] ∉ Cslib.CookLevin.SATLang := by
      rintro ⟨φ, hφ, _⟩
      simp [encodeCNF] at hφ
    simp [satDec, hn]

private def twoPoints (budget : ℕ) : Clustering.ClusteringInstance :=
  ([[0, 2], [2, 0]], 1, budget)

-- Both orientations of the unique off-diagonal pair count, so the single cluster costs `4`.
private theorem twoPoints_four : ClusteringSumOfDistancesFeasible (twoPoints 4) :=
  ⟨fun _ => ⟨0, Nat.one_pos⟩, fun j => ⟨⟨0, Nat.two_pos⟩, Fin.ext (Nat.lt_one_iff.mp j.isLt).symm⟩,
    by decide⟩

private theorem twoPoints_three : ¬ ClusteringSumOfDistancesFeasible (twoPoints 3) := by
  rintro ⟨c, -, hc⟩
  have h : c = fun _ => ⟨0, Nat.one_pos⟩ :=
    funext fun x => Fin.ext (Nat.lt_one_iff.mp (c x).isLt)
  subst h
  revert hc
  decide

example : clusteringSumOfDistancesDec (bitEncode (twoPoints 4)) = true := by
  simp only [clusteringSumOfDistancesDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold Clustering.WellFormed; decide, twoPoints_four⟩

example : clusteringSumOfDistancesDec (bitEncode (twoPoints 3)) = false := by
  simp only [clusteringSumOfDistancesDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => twoPoints_three h.2

example : clusteringSumOfDistancesDec [true] = false := by
  have h : bitDecode (α := Clustering.ClusteringInstance) [true] = none := rfl
  simp [clusteringSumOfDistancesDec, h]

end CSLibExtTest.Complexity.NPComplete.ClusteringSumOfDistances
