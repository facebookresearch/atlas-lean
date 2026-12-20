/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.NagareruDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.Nagareru

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : NagareruInstance) :
    nagareruDec (bitEncode i) = true ↔ WellFormed i ∧ NagareruFeasible i := by
  simp [nagareruDec, bitDecode_bitEncode]

/-- The instance type. -/
private abbrev Inst : Type := NagareruInstance

/-- The grid graph of a `2 × 2` board. -/
private abbrev G2 : SimpleGraph (Fin 2 × Fin 2) :=
  SimpleGraph.pathGraph 2 □ SimpleGraph.pathGraph 2

/-- Cells of a `2 × 2` board sharing a side are adjacent. -/
private theorem adj (x y : Fin 2 × Fin 2)
    (h : (x.1 = y.1 ∧ (x.2 : ℕ) + (y.2 : ℕ) = 1) ∨ (x.2 = y.2 ∧ (x.1 : ℕ) + (y.1 : ℕ) = 1)) :
    G2.Adj x y := by
  rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj]
  omega

/-- The square loop around a `2 × 2` board. -/
private def square : G2.Walk (0, 0) (0, 0) :=
  .cons (adj (0, 0) (0, 1) (Or.inl ⟨rfl, rfl⟩)) <|
  .cons (adj (0, 1) (1, 1) (Or.inr ⟨rfl, rfl⟩)) <|
  .cons (adj (1, 1) (1, 0) (Or.inl ⟨rfl, rfl⟩)) <|
  .cons (adj (1, 0) (0, 0) (Or.inr ⟨rfl, rfl⟩)) .nil

/-- The square loop is a cycle through all four cells. -/
private theorem square_isCycle : square.IsCycle := by
  rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
  exact ⟨by decide, by simp [square], by decide⟩

/-- The square loop starts at the first cell. -/
private theorem zero_mem : ((0, 0) : Fin 2 × Fin 2) ∈ square.support := by decide

/-- A `1 × 1` grid has no edges, so no cycle at all. -/
private theorem no_cycle_1x1 {m n : ℕ} (hm : m = 1) (hn : n = 1) (u : Fin m × Fin n)
    (c : (SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n).Walk u u) : ¬ c.IsCycle := by
  subst hm hn
  intro hc
  cases c with
  | nil => exact hc.ne_nil rfl
  | cons h _ =>
    rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj] at h
    omega


/-- A `2 × 2` board with the code `a` in its first cell and white cells elsewhere. -/
private abbrev board (a : ℕ) : Inst := [[a, 0], [0, 0]]

/-- Without black arrow cells no wind blows anywhere. -/
private theorem not_windy (x : Fin 2 × Fin 2) (w : ℕ) (hw : w < 4) : ¬ Windy (board 0) x w := by
  rintro ⟨b, hb, -⟩
  have : entry (board 0) b = 0 := by fin_cases b <;> rfl
  omega

/-- The square loop solves the white `2 × 2` board. -/
private theorem square_solves : Solves (board 0) square := by
  have h0 : ∀ x : Fin 2 × Fin 2, entry (board 0) x = 0 := by intro x; fin_cases x <;> rfl
  refine ⟨fun x _ => by rw [h0 x]; decide, fun x h _ => by rw [h0 x] at h; omega,
    fun d _ a _ h => by rw [h0 d.fst, h0 d.snd] at h; omega, fun d _ w hw h => ?_,
    fun d _ _ _ _ w hw h => absurd h (not_windy _ w hw)⟩
  rcases h with h | h <;> exact absurd h (not_windy _ w hw)

/-- The white `2 × 2` board is solved by the square loop: accepted. -/
example : nagareruDec (bitEncode (board 0)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, _, square, square_isCycle, square_solves⟩

/-- A `1 × 1` board has no cycle, so it is unsolvable. -/
private theorem single_infeasible : ¬ NagareruFeasible ([[0]] : Inst) := by
  rintro ⟨u, _ | @⟨_, v, _, h, _⟩, hc, -⟩
  · exact hc.ne_nil rfl
  · have h₁ : (u.1 : ℕ) < 1 := u.1.2
    have h₂ : (u.2 : ℕ) < 1 := u.2.2
    have h₃ : (v.1 : ℕ) < 1 := v.1.2
    have h₄ : (v.2 : ℕ) < 1 := v.2.2
    rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj] at h
    omega

/-- The decision problem rejects the well-formed `1 × 1` board. -/
example : WellFormed ([[0]] : Inst) ∧ nagareruDec (bitEncode ([[0]] : Inst)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  cases h : nagareruDec (bitEncode ([[0]] : Inst))
  · rfl
  · exact absurd ((dec_bitEncode _).1 h).2 single_infeasible

/-- The loop passes only through white cells: with a black first cell the square loop fails. -/
example : ¬ Solves (board 5) square := fun h =>
  absurd (h.1 ((0, 0) : Fin 2 × Fin 2) zero_mem) (by decide)

/-- A code above `9` is malformed. -/
example : ¬ WellFormed (board 10) := by unfold WellFormed; decide

/-- A ragged board is malformed. -/
example : ¬ WellFormed ([[0, 0], [0]] : Inst) := by unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : nagareruDec [true] = false := by
  have h : bitDecode (α := NagareruInstance) [true] = none := rfl
  simp [nagareruDec, h]

end MetaMathlibExt.Complexity.NPComplete.Nagareru
