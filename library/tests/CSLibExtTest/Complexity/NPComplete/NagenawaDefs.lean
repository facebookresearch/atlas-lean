/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.NagenawaDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.Nagenawa

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : NagenawaInstance) :
    nagenawaDec (bitEncode i) = true ↔ WellFormed i ∧ NagenawaFeasible i := by
  simp [nagenawaDec, bitDecode_bitEncode]

/-- The instance type. -/
private abbrev Inst : Type := NagenawaInstance

/-- The `2 × 2` grid is connected. -/
private theorem g2_connected : (grid 2 2).Connected :=
  (SimpleGraph.connected_pathGraph_add_one 1).boxProd (SimpleGraph.connected_pathGraph_add_one 1)

/-- One region `0` filling a `2 × 2` board, with the clue `e`. -/
private abbrev board (e : Bool × ℕ) : Inst := ([[0, 0], [0, 0]], [e])

/-- Every cell of the board lies in region `0`. -/
private theorem region_zero (e : Bool × ℕ) (p : Cell (board e)) : region (board e) p = 0 := by
  fin_cases p <;> rfl

/-- The one-region board is well formed when its clue is numbered or stores `0`. -/
private theorem board_wellFormed (e : Bool × ℕ) (he : e.1 = false → e.2 = 0) :
    WellFormed (board e) := by
  refine ⟨Nat.zero_lt_two, Nat.zero_lt_two, fun row h => ?_, fun row h k hk => ?_,
    fun k hk => ?_, by simpa using he⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp at hk <;> simp [hk]
  obtain rfl : k = 0 := by simpa using hk
  rw [show {p : Cell (board e) | region (board e) p = 0} = Set.univ from
    Set.eq_univ_of_forall (region_zero e)]
  exact (SimpleGraph.induceUnivIso _).connected_iff.2 g2_connected

/-- An unnumbered region needs no loop: accepted. -/
example : nagenawaDec (bitEncode (board (false, 0))) = true :=
  (dec_bitEncode _).2 ⟨board_wellFormed _ (fun _ => rfl), [], by simp, by simp,
    fun k hk h => by simp at hk; subst hk; simp at h⟩

/-- The only rectangular loop of a `2 × 2` grid runs around it and crosses all four cells. -/
private theorem loop_eq (L : Loop) (h : IsLoop 2 2 L) : L = (0, 0, 1, 1) := by
  obtain ⟨a, b, c, d⟩ := L
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  simp only at h₁ h₂ h₃ h₄
  simp only [Prod.mk.injEq]
  omega

/-- The loop around the `2 × 2` grid crosses every cell. -/
private theorem crosses_all (r c : ℕ) (hr : r < 2) (hc : c < 2) : Crosses (0, 0, 1, 1) r c := by
  simp only [Crosses]
  omega

/-- The numbered region `1` cannot be solved: no loop crosses no cell, and any loop crosses all
four. -/
private theorem one_infeasible : ¬ NagenawaFeasible (board (true, 1)) := by
  rintro ⟨S, hL, -, hn⟩
  have h := hn 0 (by decide) rfl
  simp only [List.getD_cons_zero] at h
  by_cases hS : S = []
  · subst hS
    simp at h
  · obtain ⟨L, hLS⟩ := List.exists_mem_of_ne_nil S hS
    have hL0 := loop_eq L (hL L hLS)
    subst hL0
    have huniv : {p : Cell (board (true, 1)) |
        region (board (true, 1)) p = 0 ∧ ∃ L ∈ S, Crosses L p.1 p.2} = Set.univ :=
      Set.eq_univ_of_forall fun p =>
        ⟨region_zero _ p, _, hLS, crosses_all _ _ p.1.2 p.2.2⟩
    rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card] at h
    exact absurd h (by decide)

/-- The decision problem rejects the well-formed board with the clue `1`. -/
example : WellFormed (board (true, 1)) ∧ nagenawaDec (bitEncode (board (true, 1))) = false := by
  refine ⟨board_wellFormed _ (fun h => absurd h (by decide)), ?_⟩
  cases h : nagenawaDec (bitEncode (board (true, 1)))
  · rfl
  · exact absurd ((dec_bitEncode _).1 h).2 one_infeasible

/-- With the clue `4` the loop around the grid crosses all four cells. -/
example : NagenawaFeasible (board (true, 4)) := by
  refine ⟨[(0, 0, 1, 1)], fun L hL => ?_, by simp, fun k hk _ => ?_⟩
  · simp only [List.mem_singleton] at hL
    subst hL
    unfold IsLoop
    decide
  obtain rfl : k = 0 := by simpa using hk
  have huniv : {p : Cell (board (true, 4)) |
      region (board (true, 4)) p = 0 ∧ ∃ L ∈ [((0, 0, 1, 1) : Loop)], Crosses L p.1 p.2} =
        Set.univ :=
    Set.eq_univ_of_forall fun p =>
      ⟨region_zero _ p, _, List.mem_singleton_self _, crosses_all _ _ p.1.2 p.2.2⟩
  rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card]
  decide

/-- An unnumbered region storing a number is malformed, although no loop is needed. -/
example : NagenawaFeasible (board (false, 3)) ∧ ¬ WellFormed (board (false, 3)) :=
  ⟨⟨[], by simp, by simp, fun k hk h => by simp at hk; subst hk; simp at h⟩,
    fun h => absurd (h.2.2.2.2.2 _ (List.mem_singleton_self _) rfl) (by decide)⟩

/-- A region index without a clue is malformed. -/
example : ¬ WellFormed (([[0, 1]], [(false, 0)]) : Inst) := fun h =>
  absurd h.2.2.2.1 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : nagenawaDec [true] = false := by
  have h : bitDecode (α := NagenawaInstance) [true] = none := rfl
  simp [nagenawaDec, h]

end MetaMathlibExt.Complexity.NPComplete.Nagenawa
