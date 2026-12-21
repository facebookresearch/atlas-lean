/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.KingdominoDefs
import Mathlib.Combinatorics.SimpleGraph.Hasse

namespace MetaMathlibExt.Complexity.NPComplete.Kingdomino

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : KingdominoInstance) :
    kingdominoDec (bitEncode i) = true ↔ WellFormed i ∧ KingdominoFeasible i := by
  simp [kingdominoDec, bitDecode_bitEncode]

/-- The instance type. -/
private abbrev Inst : Type := KingdominoInstance

/-- Consecutive integers are adjacent in the Hasse diagram of `ℤ`. -/
private theorem hasse_succ (a : ℤ) : (SimpleGraph.hasse ℤ).Adj a (a + 1) := by
  rw [SimpleGraph.hasse_adj]
  exact Or.inl ⟨lt_add_one a, fun c h₁ h₂ => by omega⟩

/-- The positions `(1, 0)` and `(2, 0)` are adjacent, and `(1, 0)` touches the tower. -/
private theorem can_place (d : Domino) : CanPlace [] d (1, 0) (2, 0) := by
  refine ⟨?_, by decide, by decide, by simp, Or.inl (Or.inl ?_)⟩
  · rw [SimpleGraph.boxProd_adj]
    exact Or.inl ⟨hasse_succ 1, rfl⟩
  · rw [SimpleGraph.boxProd_adj]
    exact Or.inl ⟨(hasse_succ 0).symm, rfl⟩

/-- The empty board has no region, so its score is `0`. -/
private theorem score_nil : score [] = 0 := by
  have : IsEmpty (regionGraph []).ConnectedComponent := ⟨fun C => C.ind (fun v => v.elim0)⟩
  simp [score, Finset.univ_eq_empty]

/-- With no dominoes the empty tiling scores `0`: accepted with `s = 0`. -/
example : kingdominoDec (bitEncode (([], 0) : Inst)) = true :=
  (dec_bitEncode _).2 ⟨trivial, [], ⟨rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩,
    Nat.zero_le _⟩

/-- With no dominoes the only tiling is empty and scores `0 < 1`: rejected with `s = 1`. -/
private theorem nil_one_infeasible : ¬ KingdominoFeasible (([], 1) : Inst) := by
  rintro ⟨pl, ⟨hl, -⟩, hs⟩
  rw [List.length_eq_zero_iff.1 hl] at hs
  simp [placedCells, score_nil] at hs

/-- The decision problem rejects the instance with no dominoes and `s = 1`. -/
example : WellFormed (([], 1) : Inst) ∧ kingdominoDec (bitEncode (([], 1) : Inst)) = false := by
  refine ⟨trivial, ?_⟩
  cases h : kingdominoDec (bitEncode (([], 1) : Inst))
  · rfl
  · exact absurd ((dec_bitEncode _).1 h).2 nil_one_infeasible

/-- A domino placed next to the tower is a K-tiling of one domino, meeting `s = 0`. -/
example : KingdominoFeasible (([((0, 0), (0, 0))], 0) : Inst) := by
  refine ⟨[some ((1, 0), (2, 0))], ⟨rfl, fun k hk => ⟨fun u v h => ?_, fun h => ?_⟩⟩,
    Nat.zero_le _⟩
  · obtain rfl : k = 0 := by simpa using hk
    simp only [List.getD_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simpa [placedCells] using can_place _
  · obtain rfl : k = 0 := by simpa using hk
    simp at h

/-- A domino may be lost only when it fits nowhere: dropping a placeable first domino is not a
K-tiling. -/
example : ¬ IsKTiling [((0, 0), (0, 0))] [none] := by
  rintro ⟨-, h⟩
  exact (h 0 (by decide)).2 rfl (1, 0) (2, 0) (by simpa [placedCells] using can_place _)

/-- Every instance is well formed: no instance is malformed. -/
example (i : Inst) : WellFormed i := trivial

/-- A lone continuation bit is a truncated instance encoding. -/
example : kingdominoDec [true] = false := by
  have h : bitDecode (α := KingdominoInstance) [true] = none := rfl
  simp [kingdominoDec, h]

end MetaMathlibExt.Complexity.NPComplete.Kingdomino
