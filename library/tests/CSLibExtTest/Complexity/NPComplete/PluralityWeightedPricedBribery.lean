/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PluralityWeightedPricedBribery
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import Mathlib.Algebra.BigOperators.Fin

/-! # Certificates and reductions for weighted plurality bribery -/

open MetaMathlibExt BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete PluralityWeightedPricedBribery

private def tie : PluralityWeightedPricedBriberyInstance :=
  (2, 0, [([1, 0], 3, 2), ([1, 0], 3, 5)], 2)

-- Buying only the affordable ballot produces a tie, which is sufficient.
private theorem acceptsTie : pluralityWeightedPricedBriberyDec (bitEncode tie) = true := by
  simp only [pluralityWeightedPricedBriberyDec, bitDecode_bitEncode, decide_eq_true_iff]
  have perm : [1, 0].Perm (List.range 2) := List.Perm.swap 0 1 []
  refine ⟨⟨by decide, ?_⟩, {⟨0, by decide⟩}, ?_, fun i =>
    if i.val = 0 then [0, 1] else [1, 0], ?_, ?_, ?_⟩
  · simp [tie, perm]
  · rw [Finset.sum_singleton]
    decide
  · intro i
    dsimp only
    split
    · exact List.Perm.refl _
    · exact perm
  · intro i hi
    rw [Finset.mem_singleton] at hi
    dsimp only
    rw [ite_eq_right (fun h => hi (Fin.ext h))]
    change [1, 0] = ([([1, 0], 3, 2), ([1, 0], 3, 5)].get i).1
    rcases i with ⟨_ | _ | n, h⟩
    · rfl
    · rfl
    · change n + 2 < 2 at h
      omega
  · intro a ha
    change a < 2 at ha
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · exact le_rfl
    · unfold weightedScore
      change (∑ i : Fin 2, _) ≤ (∑ i : Fin 2, _)
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      decide

example : ∃ R : List Bool × List Bool → Bool, IsPolyTime R ∧
    ∃ w, R (bitEncode tie, w) = true ∧ R ([], []) = false := by
  obtain ⟨p, R, hr, spec⟩ := pluralityWeightedPricedBribery_npComplete.1
  obtain ⟨w, _, hw⟩ := (spec _).mp acceptsTie
  refine ⟨R, hr, w, hw, ?_⟩
  apply Bool.eq_false_iff.mpr
  intro h
  have bad := (spec []).mpr ⟨[], Nat.zero_le _, h⟩
  change false = true at bad
  contradiction

-- The same polynomial map must preserve both successful and unsuccessful partitions.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    pluralityWeightedPricedBriberyDec (f (bitEncode [3, 3])) = true ∧
    pluralityWeightedPricedBriberyDec (f (bitEncode [3])) = false := by
  obtain ⟨f, hf, eq⟩ := pluralityWeightedPricedBribery_npComplete.2 _
    Partition.partition_npComplete.1
  refine ⟨f, hf, ?_, ?_⟩
  · rw [← eq, Partition.partitionDec_bitEncode]
    exact ⟨[3], (List.Sublist.refl _).cons 3, rfl⟩
  · rw [← eq, Bool.eq_false_iff, Ne, Partition.partitionDec_bitEncode]
    rintro ⟨l, _, hl⟩
    change l.sum * 2 = 3 at hl
    omega
