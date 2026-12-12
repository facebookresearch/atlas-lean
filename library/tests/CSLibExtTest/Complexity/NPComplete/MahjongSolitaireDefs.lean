/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MahjongSolitaireDefs

namespace MetaMathlibExt.Complexity.NPComplete.MahjongSolitaire

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MahjongSolitaireInstance) :
    mahjongSolitaireDec (bitEncode i) = true ↔ WellFormed i ∧ MahjongSolitaireFeasible i := by
  simp [mahjongSolitaireDec, bitDecode_bitEncode]

/-- The instance type. -/
private abbrev Inst : Type := MahjongSolitaireInstance

/-- No row of two tiles at places `0` and `1`, or of one tile, has a gap. -/
private theorem no_gap (i : Inst) (hi : ∀ a ∈ i, a.1 = 0 ∧ a.2.1 ≤ 1)
    (h0 : ∀ a ∈ i, ∀ b ∈ i, a.2.2.1 = b.2.2.1 → a.2.1 = b.2.1 ∨ ((0, 0, a.2.2.1) ∈ i.map pos ∧
      (0, 1, a.2.2.1) ∈ i.map pos)) :
    ∀ a ∈ i, ∀ b ∈ i, a.1 = b.1 → a.2.2.1 = b.2.2.1 →
      ∀ j, a.2.1 ≤ j → j ≤ b.2.1 → (a.1, j, a.2.2.1) ∈ i.map pos := by
  intro a ha b hb _ hk j h1 h2
  have ha' := hi a ha
  have hb' := hi b hb
  rw [ha'.1]
  rcases h0 a ha b hb hk with h | ⟨p0, p1⟩
  · obtain rfl : j = a.2.1 := by omega
    exact List.mem_map.2 ⟨a, ha, by simp [pos, ha'.1]⟩
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact p0
    · exact p1

/-- Two matching tiles side by side in row `0`. -/
private abbrev pair : Inst := [(0, 0, 0, 0), (0, 1, 0, 0)]

/-- Two matching tiles stacked at height `0` and `1`. -/
private abbrev stack : Inst := [(0, 0, 0, 0), (0, 0, 1, 0)]

/-- Removing the two side-by-side tiles in one move clears the board: accepted. -/
example : mahjongSolitaireDec (bitEncode pair) = true :=
  (dec_bitEncode _).2 ⟨⟨by decide, no_gap _ (by decide) (by simp [pos]), by decide, by decide⟩,
    ⟨[((0, 0, 0, 0), (0, 1, 0, 0))], by simp [Clears, Available, pos]⟩⟩

/-- The lower tile of the stack is covered, so the only possible move is blocked. -/
private theorem stack_infeasible : ¬ MahjongSolitaireFeasible stack := by
  rintro ⟨_ | ⟨⟨m1, m2⟩, s⟩, h⟩
  · simp [Clears] at h
  · obtain ⟨h1, h2, hne, -, a1, a2, -⟩ := h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
      simp_all [Available, pos]

/-- The decision problem rejects the well-formed stack. -/
example : WellFormed stack ∧ mahjongSolitaireDec (bitEncode stack) = false := by
  refine ⟨⟨by decide, no_gap _ (by decide) (by simp [pos]), by decide, by decide⟩, ?_⟩
  cases h : mahjongSolitaireDec (bitEncode stack)
  · rfl
  · exact absurd ((dec_bitEncode _).1 h).2 stack_infeasible

/-- A tile at height `1` with nothing under it is malformed, although both tiles are available. -/
example : MahjongSolitaireFeasible [(0, 0, 1, 0), (1, 0, 0, 0)] ∧
    ¬ WellFormed ([(0, 0, 1, 0), (1, 0, 0, 0)] : Inst) :=
  ⟨⟨[((0, 0, 1, 0), (1, 0, 0, 0))], by simp [Clears, Available, pos]⟩,
    fun h => absurd (h.2.2.1 _ (List.mem_cons_self ..) (by decide)) (by decide)⟩

/-- A gap in a row is malformed, although both tiles are available. -/
example : MahjongSolitaireFeasible [(0, 0, 0, 0), (0, 2, 0, 0)] ∧
    ¬ WellFormed ([(0, 0, 0, 0), (0, 2, 0, 0)] : Inst) :=
  ⟨⟨[((0, 0, 0, 0), (0, 2, 0, 0))], by simp [Clears, Available, pos]⟩,
    fun h => absurd (h.2.1 (0, 0, 0, 0) (by simp) (0, 2, 0, 0) (by simp) rfl rfl 1 (by decide)
      (by decide)) (by decide)⟩

/-- A set of three matching tiles is malformed. -/
example : ¬ WellFormed ([(0, 0, 0, 0), (0, 1, 0, 0), (0, 2, 0, 0)] : Inst) := fun h =>
  absurd (h.2.2.2 _ (List.mem_cons_self ..)) (by decide)

/-- The empty arrangement is cleared by no moves. -/
example : MahjongSolitaireFeasible [] := ⟨[], rfl⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : mahjongSolitaireDec [true] = false := by
  have h : bitDecode (α := MahjongSolitaireInstance) [true] = none := rfl
  simp [mahjongSolitaireDec, h]

end MetaMathlibExt.Complexity.NPComplete.MahjongSolitaire
