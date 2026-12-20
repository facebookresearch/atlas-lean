/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.LinearOrderingTournamentMemNP

/-!
# Tests for LINEAR ORDERING (TOURNAMENTS) membership in NP
-/

namespace CSLibExtTest.Complexity.NPComplete.LinearOrderingTournamentMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.LinearOrderingTournament

example : linearOrderingTournamentDec ∈ Cslib.Complexity.NP := linearOrderingTournament_mem_NP

private abbrev cycle : LinearOrderingTournamentInstance := (3, [(0, 1), (1, 2), (2, 0)], 2)

-- Ranks [1, 2, 0] give order [2, 0, 1]. The two forward arcs are supplied in reverse input order.
example : verify (bitEncode cycle, bitEncode (([1, 2, 0], [(2, 0), (0, 1)]) : Certificate)) =
    true := by
  rw [verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  refine ⟨?_, List.perm_append_comm (l₁ := [1, 2]) (l₂ := [0]), by decide, rfl, ?_⟩
  · unfold WellFormed cycle
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro a ha b hb hne
    simp at ha hb ⊢
    omega
  · decide

-- Repeating the same forward arc cannot meet the threshold.
example : verify (bitEncode cycle, bitEncode (([1, 2, 0], [(2, 0), (2, 0)]) : Certificate)) =
    false := by
  rw [← Bool.not_eq_true, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  exact fun h => (by decide : ¬ ([(2, 0), (2, 0)] : List (ℕ × ℕ)).Nodup) h.2.2.1

-- The arc (1, 2) goes backwards for this rank table.
example : verify (bitEncode cycle, bitEncode (([1, 2, 0], [(0, 1), (1, 2)]) : Certificate)) =
    false := by
  rw [← Bool.not_eq_true, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  intro h
  have hb := (h.2.2.2.2 (1, 2) (by simp)).2
  exact (by decide : ¬ rank [1, 2, 0] 1 < rank [1, 2, 0] 2) hb

-- The one-vertex tournament has a certificate for K = 0; zero vertices are not allowed.
example : verify (bitEncode ((1, [], 0) : LinearOrderingTournamentInstance),
    bitEncode (([0], []) : Certificate)) = true := by
  rw [verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  refine ⟨⟨by decide, by decide, by simp, ?_⟩, .refl _, by decide, rfl, by simp⟩
  intro a ha b hb hne
  dsimp at ha hb
  omega

example : verify (bitEncode ((0, [], 0) : LinearOrderingTournamentInstance),
    bitEncode (([], []) : Certificate)) = false := by
  rw [← Bool.not_eq_true, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  exact fun h => (Nat.lt_irrefl 0) h.1.1

-- Neither zero nor two orientations for a pair give a tournament, even with threshold zero.
example : verify (bitEncode ((2, [], 0) : LinearOrderingTournamentInstance),
    bitEncode (([1, 0], []) : Certificate)) = false := by
  rw [← Bool.not_eq_true, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  intro h
  simpa using h.1.2.2.2 0 (by decide) 1 (by decide) (by decide)

example : verify (bitEncode ((2, [(0, 1), (1, 0)], 0) : LinearOrderingTournamentInstance),
    bitEncode (([1, 0], []) : Certificate)) = false := by
  rw [← Bool.not_eq_true, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  intro h
  exact (h.1.2.2.1 (0, 1) (by decide)).2.2.2 (by decide)

-- An unterminated instance or certificate fails the decoding check.
example : verify ([true], []) = false := by decide +kernel
example : verify (bitEncode cycle, [true]) = false := by
  have h : bitDecode (α := Certificate) [true] = none := by decide +kernel
  simp [verify, h]

end CSLibExtTest.Complexity.NPComplete.LinearOrderingTournamentMemNP
