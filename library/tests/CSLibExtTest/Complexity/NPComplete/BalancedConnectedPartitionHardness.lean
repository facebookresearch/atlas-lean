/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.BalancedConnectedPartitionHardness

/-! # Tests for the reduction from SAT to BALANCED CONNECTED PARTITION -/

namespace MetaMathlibExt.Complexity.NPComplete.BalancedConnectedPartition

open BitstringEncoding

example : Cslib.Complexity.PolyManyOneRed
    Cslib.CookLevin.satDec balancedConnectedPartitionDec :=
  satDec_polyManyOneRed_balancedConnectedPartition

private theorem dec_iff (i : BalancedConnectedPartitionInstance) :
    balancedConnectedPartitionDec (bitEncode i) = true ↔
      WellFormed i ∧ BalancedConnectedPartitionFeasible i := by
  simp [balancedConnectedPartitionDec, bitDecode_bitEncode]

/-! ### The question: both parts must be connected -/

-- The path `0 - 1 - 2` with vertex weights `1, 2, 1`.
private abbrev path (K : ℕ) : BalancedConnectedPartitionInstance :=
  (3, [(0, 1), (1, 2)], [1, 2, 1], K)

private theorem adj_iff (K : ℕ) (u v : Fin 3) :
    (Graph (path K)).Adj u v ↔ u ≠ v ∧ (u = 1 ∨ v = 1) := by
  refine (SimpleGraph.fromRel_adj _ _ _).trans ?_
  change u ≠ v ∧ ((u.val, v.val) ∈ [(0, 1), (1, 2)] ∨ (v.val, u.val) ∈ [(0, 1), (1, 2)]) ↔ _
  decide +revert

private theorem wellFormed_path (K : ℕ) (hK : 0 < K) : WellFormed (path K) := by
  refine ⟨?_, .of_isUniversal (v := (1 : Fin 3)) fun v hv => (adj_iff K 1 v).mpr ⟨hv, .inl rfl⟩,
    rfl, hK⟩
  change [(0, 1), (1, 2)].Nodup ∧ ∀ e ∈ [(0, 1), (1, 2)],
    e.1 < 3 ∧ e.2 < 3 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ [(0, 1), (1, 2)]
  decide

-- Cutting off the end vertex `0` gives balance `1`.
example : balancedConnectedPartitionDec (bitEncode (path 1)) = true := by
  refine (dec_iff _).mpr ⟨wellFormed_path 1 one_pos, ({0} : Finset (Fin 3)), by decide, by decide,
    .of_isUniversal (v := ⟨0, by simp⟩) ?_, .of_isUniversal (v := ⟨1, by simp⟩) ?_, by decide⟩
  · rintro ⟨v, hv⟩ hne
    exact absurd (Subtype.ext (by simpa using hv : v = 0).symm) hne
  · rintro ⟨v, hv⟩ hne
    exact (adj_iff 1 1 v).mpr ⟨fun h => hne (Subtype.ext h), .inl rfl⟩

-- Balance `2` needs the middle vertex against both ends, and the ends are not adjacent.
example : balancedConnectedPartitionDec (bitEncode (path 2)) = false := by
  have ends : ¬((Graph (path 2)).induce (({0, 2} : Finset (Fin 3)) : Set (Fin 3))).Connected := by
    have hbot : (Graph (path 2)).induce (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) = ⊥ := by
      ext ⟨u, hu⟩ ⟨v, hv⟩
      have h : ∀ w ∈ ({0, 2} : Finset (Fin 3)), w ≠ 1 := by decide
      simp [adj_iff, h u hu, h v hv]
    have : Nontrivial (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) :=
      ⟨⟨0, by simp⟩, ⟨2, by simp⟩, by simp⟩
    rw [hbot]
    exact SimpleGraph.not_connected_bot
  have cases : ∀ S : Finset (Fin 3),
      2 ≤ min (∑ v ∈ S, weight (path 2) v) (∑ v ∈ Sᶜ, weight (path 2) v) →
        S = {0, 2} ∨ Sᶜ = {0, 2} := by decide
  rw [Bool.eq_false_iff, ne_eq, dec_iff]
  rintro ⟨-, (S : Finset (Fin 3)), -, -, h₁, h₂, hK⟩
  rcases cases S hK with h | h
  · exact ends (h ▸ h₁)
  · exact ends (h ▸ h₂)

/-! ### The reduction -/

-- The PARTITION entries `1, 1` have total `2`; the hubs come before the two item vertices.
example : doubled (bitEncode ([1, 1] : List ℕ)) = (2, [2, 2]) := by decide

example : inst 2 [2, 2] =
    (4, [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3)], [3, 3, 2, 2], 5) := by decide

-- Equal entries stay separate items, so one of them can go to each side.
example : balancedConnectedPartitionDec (bitEncode (inst 2 [2, 2])) = true :=
  (dec_iff _).mpr ⟨wellFormed_inst _ _, (feasible_inst (by simp)).mpr ⟨by simp, [2], by simp, rfl⟩⟩

-- Without entries the two hubs are the two sides.
example : balancedConnectedPartitionDec (bitEncode (inst 0 [])) = true :=
  (dec_iff _).mpr ⟨wellFormed_inst _ _, (feasible_inst (by simp)).mpr ⟨by simp, [], by simp, rfl⟩⟩

-- The single entry `1` has an odd total.
example : balancedConnectedPartitionDec (bitEncode (inst 1 [2])) = false := by
  rw [Bool.eq_false_iff, ne_eq, dec_iff, feasible_inst (by simp)]
  rintro ⟨-, -, s, hs, h⟩
  rcases List.sublist_singleton.mp hs with rfl | rfl <;> simp at h

-- The noncanonical payload `[false]` decodes as the entry `2`.
example : doubled (delimit [false]) = (2, [4]) := by decide

-- A truncated frame decodes to no list and is sent to a no-instance.
example : doubled [true] = (1, []) := by decide

example : balancedConnectedPartitionDec (bitEncode (inst 1 [])) = false := by
  rw [Bool.eq_false_iff, ne_eq, dec_iff, feasible_inst (by simp)]
  simp

end MetaMathlibExt.Complexity.NPComplete.BalancedConnectedPartition
