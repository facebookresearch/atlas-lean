/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CliqueUnitThreeTrackMemNP

namespace MetaMathlibExt.Complexity.NPComplete.CliqueUnitThreeTrack

open BitstringEncoding (bitEncode bitDecode_bitEncode)

example : cliqueUnitThreeTrackDec ∈ Cslib.Complexity.NP := cliqueUnitThreeTrack_mem_NP

-- A triangle with one isolated vertex and mixed edge orientations.
private abbrev triangle (k : ℕ) : CliqueUnitThreeTrackInstance :=
  (4, [(0, 1), (2, 1), (2, 0)], k)

-- Track j realises just the edge opposite vertex j, by contact at a closed endpoint.
private def start (v : Fin 4) (j : Fin 3) : ℕ :=
  if v = 3 then 5 else if v.val = j.val then 3 else if v.val = (j.val + 1) % 3 then 1 else 0

private theorem valid (k : ℕ) (hk : 0 < k) (hb : k ≤ 4) : WellFormed (triangle k) := by
  refine ⟨by dsimp [triangle]; decide, ⟨fun v j => start v j, ?_⟩, hk, hb⟩
  simp only [Graph, triangle, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    Set.Icc_inter_Icc, Set.nonempty_Icc, sup_le_iff, le_inf_iff, ← Nat.cast_one (R := ℝ),
    ← Nat.cast_add, Nat.cast_le]
  decide

example : cliqueUnitThreeTrackDec (bitEncode (triangle 3)) = true := by
  simp only [cliqueUnitThreeTrackDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨valid _ (by decide) (by decide), {0, 1, 2}, by decide, ?_⟩
  simp only [SimpleGraph.IsClique, Set.Pairwise, Graph, triangle,
    Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, Finset.mem_coe]
  decide

example : WellFormed (triangle 4) ∧ cliqueUnitThreeTrackDec (bitEncode (triangle 4)) = false := by
  have h : ¬CliqueUnitThreeTrackFeasible (triangle 4) := by
    rintro ⟨S, hs, hc⟩
    have hu : S = Finset.univ := Finset.eq_univ_of_card _
      (le_antisymm (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact hs))
    subst S
    have he := hc (x := 0) (y := 3) (by simp) (by simp) (by decide)
    simp [Graph, triangle, Cslib.Complexity.Karp.edgeGraph] at he
  exact ⟨valid _ (by decide) (by decide), by simp [cliqueUnitThreeTrackDec, bitDecode_bitEncode, h]⟩

-- With no edges a singleton clique is still possible, for any positive binary vertex count.
example (n : ℕ) :
    cliqueUnitThreeTrackDec (bitEncode ((n + 1, [], 1) : CliqueUnitThreeTrackInstance)) = true := by
  simp only [cliqueUnitThreeTrackDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by simp, ⟨fun v _ => ((2 * v.val : ℕ) : ℝ), ?_⟩, Nat.zero_lt_one, Nat.succ_pos _⟩,
    {0}, by simp, by simp⟩
  intro u v h
  refine iff_of_false (by simp [Graph, Cslib.Complexity.Karp.edgeGraph]) ?_
  simp only [Set.Icc_inter_Icc, Set.nonempty_Icc, sup_le_iff, le_inf_iff,
    ← Nat.cast_one (R := ℝ), ← Nat.cast_add, Nat.cast_le]
  rintro ⟨_, h₁, h₂⟩
  exact h (Fin.ext (by omega))

end MetaMathlibExt.Complexity.NPComplete.CliqueUnitThreeTrack
