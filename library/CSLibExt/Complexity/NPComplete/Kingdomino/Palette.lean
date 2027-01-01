/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.Kingdomino.Recover
import Mathlib.Tactic.FinCases

/-!
# Color separation in the reduction

The different vertex blocks have disjoint intervals of positive colors. Test colors are
outside all those intervals, and endpoint taps use only terminal colors within them.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Kingdomino.Reduction

variable {B C D : List PlacedCell} {i k j n : ℕ} {c : ℕ × ℕ} {τ σ : List Domino}

/-- Each cell in the inventory of `core i` has color zero, a color in `Hub i`, or color
`wire i k 0` for some `k < 3`. -/
theorem core_colors (h : c ∈ stock (core i)) :
    c.1 = 0 ∨ Hub i c.1 ∨ ∃ k < 3, c.1 = wire i k 0 := by
  have hl : Hub i (lower i) := by unfold Hub lower; omega
  have hu : Hub i (upper i) := by unfold Hub upper; omega
  have hv (l : ℕ) (h : l < 3) : Hub i (bar i l) := by unfold Hub bar; omega
  have ht (x : ℕ) (h : x < 3) : ∃ k < 3, wire i x 0 = wire i k 0 := ⟨x, h, rfl⟩
  suffices ∀ a ∈ stock (core i), a.1 = 0 ∨ Hub i a.1 ∨ ∃ k < 3, a.1 = wire i k 0 from this c h
  simp only [stock, core, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
    List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, tile, hl, hu,
    hv 0 (by decide), hv 1 (by decide), hv 2 (by decide), ht 0 (by decide), ht 1 (by decide),
    ht 2 (by decide), true_or, or_true, and_self, eq_self]

/-- For each cell in the inventory of the chains of selector `i` for the listed ports, there
exist a port `k` in the list and a stage `a ≤ 401` such that the color is `wire i k a`. -/
theorem chain_list_colors {l : List ℕ} (h : c ∈ stock (l.flatMap (chain i))) :
    ∃ k ∈ l, ∃ a ≤ 401, c.1 = wire i k a := by
  obtain ⟨d, hd, he⟩ := List.mem_flatMap.mp h
  obtain ⟨k, hk, hd⟩ := List.mem_flatMap.mp hd
  exact ⟨k, hk, chain_colors (i := i) (k := k) (List.mem_flatMap.mpr ⟨d, hd, he⟩)⟩

/-- Positive block colors belong to the block's interval. -/
theorem block_colors (h : c ∈ stock (block i)) : c.1 = 0 ∨ Zone i c.1 := by
  have aux : block i = (List.replicate 6 (tile 0 0) ++ core i) ++
      [0, 1, 2].flatMap (chain i) := by simp [block]
  rw [aux] at h
  simp only [stock, List.flatMap_append, List.mem_append] at h
  rcases h with (h | h) | h
  · obtain ⟨d, hd, he⟩ := List.mem_flatMap.mp h
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact .inl rfl
  · rcases core_colors h with h | h | ⟨k, hk, he⟩
    · exact .inl h
    · right; unfold Hub at h; unfold Zone; omega
    · rw [he]; exact .inr (wire_zone hk (Nat.zero_le _)).1
  · obtain ⟨k, hk, a, ha, e⟩ := chain_list_colors (i := i) (l := [0, 1, 2]) h
    rw [e]
    exact .inr (wire_zone (by simp at hk; omega) ha).1

/-- Every cell of `B` has color at most seven or a color in `Zone j` for some `j < i`. -/
def Prior (B : List PlacedCell) (i : ℕ) :=
  ∀ c ∈ B, c.2.1 ≤ 7 ∨ ∃ j < i, Zone j c.2.1

/-- If `Prior B i` holds, every color in `Zone i` is absent from `B`. -/
theorem Prior.free (h : Prior B i) : ∀ x, Zone i x → Absent B x := by
  intro x hx c hc
  have he := h c hc
  unfold Zone at hx he
  rcases he with he | ⟨j, hj, he⟩ <;> omega

/-- A play of the starter and the first `n` vertex blocks uses only prior colors. -/
theorem prior_blocks (p : Plays [] (start ++ (List.range n).flatMap block) B) : Prior B n := by
  intro c hc
  rcases p.source hc with h | h
  · exact (List.not_mem_nil h).elim
  simp only [stock, List.flatMap_append, List.mem_append] at h
  rcases h with h | h
  · left
    simp only [start, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false, tile] at h
    rcases h with e | e | e | e | e | e | e | e <;> rw [e] <;> decide
  · obtain ⟨d, hd, he⟩ := List.mem_flatMap.mp h
    obtain ⟨j, hj, hd⟩ := List.mem_flatMap.mp hd
    rcases block_colors (i := j) (c := c.2) (List.mem_flatMap.mpr ⟨d, hd, he⟩) with e | e
    · exact .inl (by omega)
    · exact .inr ⟨j, List.mem_range.mp hj, e⟩

/-- If `Prior B n` holds, the contact and prize colors are fresh from test zero onward. -/
theorem Prior.fresh (h : Prior B n) : Fresh B 0 := by
  intro j k hk _
  have ha (x : ℕ) (hx : 10000 * j + 3000 ≤ x) (hy : x < 10000 * j + 10000) :
      Absent B x := by
    intro c hc
    rcases h c hc with he | ⟨l, _, he⟩
    · omega
    · unfold Zone at he
      rcases le_or_gt l j <;> omega
  refine ⟨ha _ ?_ ?_, ha _ ?_ ?_, ha _ ?_ ?_⟩ <;> simp only [contact, prize] <;> omega

private theorem not_hub_wire {v} : ¬Hub i (wire v k 401) := by
  unfold Hub wire
  rcases le_or_gt v i <;> omega

private theorem test_avoids (u v j k : ℕ) (hk : k < 3) (i : ℕ) :
    ∀ c ∈ stock (test j u v k), ¬Hub i c.1 := by
  have hp : ¬Hub i (prize j k) := by unfold Hub prize; rcases le_or_gt j i <;> omega
  have hc (s : ℕ) (hs : s ≤ 1) : ¬Hub i (contact j k s) := by
    unfold Hub contact; rcases le_or_gt j i <;> omega
  simp [test, tap, stock, tile, hp, hc 0 (by decide), hc 1 (by decide), not_hub_wire]

/-- Playing any remaining edge tests leaves every hub and bridge unchanged. -/
theorem hub_before_tests {l : List ((ℕ × ℕ) × ℕ)} (p : Plays B (l.flatMap checks) C)
    (i : ℕ) (a : PlacedCell) (ha : a ∈ C) (hh : Hub i a.2.1) : a ∈ B := by
  rcases p.source ha with h | h
  · exact h
  obtain ⟨d, hd, he⟩ := List.mem_flatMap.mp h
  obtain ⟨e, _, hd⟩ := List.mem_flatMap.mp hd
  have h : a.2 ∈ stock (checks e) := List.mem_flatMap.mpr ⟨d, hd, he⟩
  simp only [checks, stock, List.flatMap_append, List.mem_append] at h
  rcases h with (h | h) | h
  · exact (test_avoids _ _ _ 0 (by decide) _ _ h hh).elim
  · exact (test_avoids _ _ _ 1 (by decide) _ _ h hh).elim
  · exact (test_avoids _ _ _ 2 (by decide) _ _ h hh).elim

end MetaMathlibExt.Complexity.NPComplete.Kingdomino.Reduction
