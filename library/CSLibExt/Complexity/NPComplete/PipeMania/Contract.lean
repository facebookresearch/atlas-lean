/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PipeMania.Match

/-!
# Lifting the traversed edges to visits

After extracting the ring matchings, every used edge is a step of the subdivided wiring.
The extra step across the cut costs just one in the upper bound, less than the difference
of 24 between the two lengths of a switch.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout

open Switch

variable {c : List (List ℕ)} {s : Finset (Fin c.length)} {q x y : ℕ} {w : List (ℕ × ℕ)}

/-- The undirected step starting at a visit. This includes the jump over the cut. -/
def edgeOf (u : Visit c s) : Sym2 (ℕ × ℕ) := s(project u, project (advance u))

/-- All edges used by a route are represented among the steps of these switch settings. -/
def Lifts (q : ℕ) (c : List (List ℕ)) (w : List (ℕ × ℕ)) (s : Finset (Fin c.length)) : Prop :=
  ∀ e ∈ usedEdges (board q c) w, ∃ u : Visit c s, edgeOf u = e

private theorem wire_lift (p : Port c) (j : ℕ) (hj : j < 2 * altitude c p + across c p) :
    ∃ u : Visit c s, edgeOf u = s(wirePoint c p j, wirePoint c p (j + 1)) := by
  refine ⟨⟨(p, false), ⟨j, by rw [span_wire]; exact hj⟩⟩, ?_⟩
  rw [edgeOf, project_advance]
  rfl

private theorem lift_vertical (p : Port c) (hx : Leg c p x) (hy : 16 ≤ y)
    (hy' : y < 16 + altitude c p) : ∃ u : Visit c s, edgeOf u = vert y x := by
  have hd := across_cases p
  rcases hx with rfl | rfl
  · obtain ⟨u, hu⟩ := wire_lift (s := s) p (y - 16) (by omega)
    refine ⟨u, ?_⟩
    rw [hu, vert]
    apply Sym2.eq_iff.mpr
    left
    simp only [wirePoint, Prod.ext_iff]
    split_ifs <;> dsimp only <;> omega
  · let k := 2 * altitude c p + across c p - (y - 16) - 1
    obtain ⟨u, hu⟩ := wire_lift (s := s) p k (by unfold k; omega)
    refine ⟨u, ?_⟩
    rw [hu, vert]
    apply Sym2.eq_iff.mpr
    right
    simp only [wirePoint, Prod.ext_iff, k]
    split_ifs <;> dsimp only <;> omega

set_option maxHeartbeats 600000 in
-- Split the two possible directions and the two bends of the horizontal segment.
private theorem lift_bar (p : Port c) (hx : Bar c p x) (hx' : Bar c p (x + 1)) :
    ∃ u : Visit c s, edgeOf u = horiz (16 + altitude c p) x := by
  have hd : startCol c p + across c p = endCol c p ∨
      endCol c p + across c p = startCol c p :=
    ((across_cases p).resolve_left fun h => hx.1 h.1).2.2
  have ht := high_wire p
  have h₁ := hx.2
  have h₂ := hx'.2
  by_cases he : startCol c p ≤ endCol c p
  · obtain ⟨u, hu⟩ := wire_lift (s := s) p (altitude c p + (x - startCol c p)) (by omega)
    refine ⟨u, ?_⟩
    rw [hu, horiz]
    apply Sym2.eq_iff.mpr
    left
    simp only [wirePoint, Prod.ext_iff, he, ↓reduceIte]
    split_ifs <;> dsimp only <;> omega
  · obtain ⟨u, hu⟩ := wire_lift (s := s) p (altitude c p + (startCol c p - (x + 1))) (by omega)
    refine ⟨u, ?_⟩
    rw [hu, horiz]
    apply Sym2.eq_iff.mpr
    right
    simp only [wirePoint, Prod.ext_iff, he, ↓reduceIte]
    split_ifs <;> dsimp only <;> omega

private def Terminal (v : ℕ × ℕ) : Prop := v.1 = 16 ∧ v.2 % 4 = 0

private theorem endpoints (p : Port c) (b : Bool) :
    Terminal (gapPoint c p b 0) ∧ Terminal (gapPoint c p b (gapLength p.2 b)) := by
  cases b
  · simp [Terminal, gapPoint, gapLength, input, address, column]
    omega
  · by_cases hk : p.2 = 0
    · simp [Terminal, gapPoint, gapLength, input, address, column, hk]
      omega
    · simp [Terminal, gapPoint, gapLength, input, address, column, hk]
      omega

private theorem from_gap {a b : ℕ × ℕ} (ha : IsFree (board q c) a) (hb : IsFree (board q c) b)
    (h : a.1 ≤ 16) (e : Adjacent a b) (ht : ¬Terminal a) :
    ∃ (p : Port c) (d : Bool) (j : ℕ), j < gapLength p.2 d ∧ gapEdge c p d j = s(a, b) := by
  obtain ⟨p, d, j, hj, rfl⟩ := on_gap ha h
  have hp : 0 < j := Nat.pos_of_ne_zero fun he => ht (he.symm ▸ (endpoints p d).1)
  have hu := lt_of_le_of_ne hj fun he => ht (he.symm ▸ (endpoints p d).2)
  rcases gap_neighbors hp hu hb e with rfl | rfl
  · exact ⟨p, d, j - 1, by omega, by rw [gapEdge, Nat.sub_add_cancel hp, Sym2.eq_swap]⟩
  · exact ⟨p, d, j, hu, rfl⟩

private theorem gap_lift {a b : ℕ × ℕ} (ha : IsFree (board q c) a) (hb : IsFree (board q c) b)
    (ha' : a.1 ≤ 16) (hb' : b.1 ≤ 16) (e : Adjacent a b) (e' : Adjacent b a) :
    ∃ (p : Port c) (d : Bool) (j : ℕ), j < gapLength p.2 d ∧ gapEdge c p d j = s(a, b) := by
  by_cases h : Terminal a
  · have hn : ¬Terminal b := by
      intro ht
      obtain ⟨_, _, he⟩ := e
      unfold Toward at he
      unfold Terminal at h ht
      omega
    rw [Sym2.eq_swap]
    exact from_gap hb ha hb' e' hn
  · exact from_gap ha hb ha' e h

private theorem wire_or_gap {a b : ℕ × ℕ} (ha : IsFree (board q c) a)
    (hb : IsFree (board q c) b) (e : Adjacent a b) :
    (a.1 ≤ 16 ∧ b.1 ≤ 16) ∨ ∃ u : Visit c s, edgeOf u = s(a, b) := by
  by_cases h : a.1 ≤ 16 ∧ b.1 ≤ 16
  · exact Or.inl h
  right
  obtain ⟨i, x⟩ := a
  obtain ⟨j, z⟩ := b
  obtain ⟨d, _, hd⟩ := e
  simp only [Toward] at hd
  rcases hd with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
  · obtain ⟨p, hp, he⟩ := vertical_edge (by dsimp at h; omega) hb ha
    rw [Sym2.eq_swap]
    exact lift_vertical p hp (by dsimp at h; omega) he
  · obtain ⟨p, he, hp, hp'⟩ := horizontal_edge (by dsimp at h; omega) ha hb
    rw [he]
    exact lift_bar p hp hp'
  · obtain ⟨p, hp, he⟩ := vertical_edge (by dsimp at h; omega) ha hb
    exact lift_vertical p hp (by dsimp at h; omega) he
  · obtain ⟨p, he, hp, hp'⟩ := horizontal_edge (by dsimp at h; omega) hb ha
    rw [Sym2.eq_swap, he]
    exact lift_bar p hp hp'

/-- For a nonempty family of at least `q` triples, some switch setting lifts all edges of a
solution on the constructed board. -/
theorem lifts_of_route (hn : 0 < c.length) (hq : q ≤ c.length) (h : Route (board q c) w) :
    ∃ s, Lifts q c w s := by
  obtain ⟨s, hs⟩ := matching hq h
  refine ⟨s, ?_⟩
  intro e he
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
  have he' := h.step_mem (show k < target (board q c) by rw [← h.1]; exact Finset.mem_range.mp hk)
  have hr := he'
  rw [Sym2.eq_swap] at hr
  have hw := wellFormed_board (q := q) hn
  have ha := h.free_of_mem hw hr
  have hb := h.free_of_mem hw he'
  have e := h.adjacent_of_mem he'
  rcases wire_or_gap (s := s) ha hb e with ⟨a, b⟩ | hu
  · obtain ⟨p, d, j, hj, ej⟩ := gap_lift ha hb a b e (h.adjacent_of_mem hr)
    have hd := (hs p d j hj).mp (ej.symm ▸ he')
    subst d
    refine ⟨⟨(p, true), ⟨j, hj⟩⟩, ?_⟩
    rw [edgeOf, project_advance]
    exact ej
  · exact hu

/-- For a nonempty family, a lift of a solution cannot select more than `q` switches. The jump
across the cut contributes only one extra step to the bound. -/
theorem Lifts.card_le (hn : 0 < c.length) (h : Route (board q c) w)
    (hl : Lifts q c w s) : s.card ≤ q := by
  have sub : usedEdges (board q c) w ⊆ (Finset.univ : Finset (Visit c s)).image edgeOf := by
    intro e he
    obtain ⟨u, rfl⟩ := hl e he
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hb := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [h.card_usedEdges, Finset.card_univ, card_visit hn (s := s) rfl, target_board,
    target_board] at hb
  have ht := s.card_le_univ
  rw [Fintype.card_fin] at ht
  omega

end MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout
