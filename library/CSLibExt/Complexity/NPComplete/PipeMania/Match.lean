/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PipeMania.RingNeighbors
import Mathlib.Tactic.FinCases

/-!
# Extracting switch settings from a route

Each port uses its vertical leg, and exactly one of its two incident ring gaps. The interior
of each gap is a chain, so use of one end is equivalent to use of the other. Going around the
ring shows that all four inputs make the same choice.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout

open Switch

variable {c : List (List ℕ)} {q j : ℕ} {w : List (ℕ × ℕ)} {v : ℕ × ℕ} {p : Port c} {b : Bool}

/-- The undirected edge at step `j` of a ring gap. -/
def gapEdge (c : List (List ℕ)) (p : Port c) (b : Bool) (j : ℕ) : Sym2 (ℕ × ℕ) :=
  s(gapPoint c p b j, gapPoint c p b (j + 1))

private theorem not_end (hn : 0 < c.length) (hq : q ≤ c.length) (h : Route (board q c) w)
    (hv : v.1 ≤ 16) : v ≠ source (board q c) ∧ v ≠ tile (board q c) w (target (board q c)) := by
  obtain ⟨y, hy, he⟩ := ends_on_tail hn hq h
  rw [source_board hn, he, height_eq]
  have : 0 < pitch c.length := by unfold pitch; omega
  simp only [Ne, Prod.ext_iff]
  omega

private theorem gap_const (hq : q ≤ c.length) (h : Route (board q c) w)
    (hj : j < gapLength p.2 b) :
    gapEdge c p b j ∈ usedEdges (board q c) w ↔ gapEdge c p b 0 ∈ usedEdges (board q c) w := by
  induction j with
  | zero => rfl
  | succ j ih =>
    refine Iff.trans ?_ (ih (by omega))
    have hn := Nat.zero_lt_of_lt p.1.isLt
    have hw := wellFormed_board (q := q) hn
    have hr := not_end hn hq h (gap_box p b hj).1
    have bound (x : ℕ × ℕ) (he : s(gapPoint c p b (j + 1), x) ∈ usedEdges (board q c) w) :
        x = gapPoint c p b j ∨ x = gapPoint c p b (j + 2) :=
      gap_neighbors (by omega) hj (h.free_of_mem hw he) (h.adjacent_of_mem he)
    constructor
    · intro he
      obtain ⟨z, hz, e⟩ := h.other_edge (x := gapPoint c p b (j + 2)) he hr.1 hr.2
      obtain rfl := (bound _ e).resolve_right hz
      rw [Sym2.eq_swap] at e
      exact e
    · intro he
      unfold gapEdge at he
      rw [Sym2.eq_swap] at he
      obtain ⟨z, hz, e⟩ := h.other_edge he hr.1 hr.2
      obtain rfl := (bound _ e).resolve_left hz
      exact e

private theorem at_input (hq : q ≤ c.length) (h : Route (board q c) w) (p : Port c) :
    gapEdge c p false 0 ∈ usedEdges (board q c) w ↔
      gapEdge c p true 0 ∉ usedEdges (board q c) w := by
  have hn := Nat.zero_lt_of_lt p.1.isLt
  have he := not_end hn hq h (v := (16, input c p)) le_rfl
  obtain ⟨r, er⟩ := (wire_bijective c).2 p
  have leg : Leg c r (input c p) := Or.inr (by rw [endCol, er])
  have hu := forced_through hq h leg (show 0 < altitude c r by have := high_wire r; omega)
    (Nat.zero_le _)
  have eq := h.fork (z := (15, input c p)) (u := (16, input c p - 1)) he.1 he.2 hu
    (by simp) (by simp) (by simp) (fun _ hm => input_neighbors p
      (h.free_of_mem (wellFormed_board hn) hm) (h.adjacent_of_mem hm))
  simpa [gapEdge, gapPoint] using eq

private def after (c : List (List ℕ)) (p : Port c) : Port c := (p.1, p.2 + 1)

private theorem off_end (p : Port c) :
    gapEdge c p false 27 = s((16, startCol c p), (15, startCol c p)) := by
  unfold gapEdge
  exact Sym2.eq_swap

private theorem on_end (p : Port c) :
    gapEdge c (after c p) true (gapLength (after c p).2 true - 1) =
      s((16, startCol c p), (16, startCol c p + 1)) := by
  rw [Sym2.eq_swap (a := (16, startCol c p))]
  obtain ⟨i, k⟩ := p
  fin_cases k <;> simp [gapEdge, after, gapLength, gapPoint, input, column, address, startCol]

private theorem at_output (hq : q ≤ c.length) (h : Route (board q c) w) (p : Port c) :
    gapEdge c p false 0 ∈ usedEdges (board q c) w ↔
      gapEdge c (after c p) true 0 ∉ usedEdges (board q c) w := by
  have hn := Nat.zero_lt_of_lt p.1.isLt
  have he := not_end hn hq h (v := (16, startCol c p)) le_rfl
  have hu := forced_through (x := startCol c p) hq h (p := p) (Or.inl rfl)
    (show 0 < altitude c p by have := high_wire p; omega) (Nat.zero_le _)
  have ht : gapLength (after c p).2 true - 1 < gapLength (after c p).2 true := by
    unfold gapLength
    split_ifs <;> decide
  have h₁ := gap_const hq h (p := p) (b := false) (j := 27) (by change 27 < 28; decide)
  have h₂ := gap_const hq h (p := after c p) (b := true) ht
  rw [← h₁, not_congr h₂.symm, off_end, on_end]
  exact h.fork he.1 he.2 hu (by simp) (by simp) (by simp) (fun _ hm => output_neighbors p
    (h.free_of_mem (wellFormed_board hn) hm) (h.adjacent_of_mem hm))

/-- With at least `q` triples, any route uses exactly the edges of one alternating family of
four gaps on each ring. -/
theorem matching (hq : q ≤ c.length) (h : Route (board q c) w) :
    ∃ s : Finset (Fin c.length), ∀ (p : Port c) (b : Bool) (j : ℕ), j < gapLength p.2 b →
      (gapEdge c p b j ∈ usedEdges (board q c) w ↔ b = decide (p.1 ∈ s)) := by
  let P := fun p => gapEdge c p true 0 ∈ usedEdges (board q c) w
  have step (p : Port c) : P p ↔ P (after c p) := by
    exact not_iff_not.mp ((at_input hq h p).symm.trans (at_output hq h p))
  let s := Finset.univ.filter fun i : Fin c.length => P (i, 0)
  have eq (p : Port c) : P p ↔ p.1 ∈ s := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨i, k⟩ := p
    fin_cases k
    · rfl
    · exact (step (i, 0)).symm
    · exact ((step (i, 0)).trans (step (i, 1))).symm
    · exact (step (i, 3))
  refine ⟨s, fun p b j hj => ?_⟩
  rw [gap_const hq h hj]
  cases b
  · rw [at_input hq h p, ← not_congr (eq p).symm]
    simp
  · exact (eq p).trans (by simp)

end MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout
