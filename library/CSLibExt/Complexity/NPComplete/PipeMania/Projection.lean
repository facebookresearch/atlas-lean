/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PipeMania.Geometry
import CSLibExt.Complexity.NPComplete.PipeMania.Passage

/-!
# A route from a single switch circuit

The only nonadjacent transition of the projected orbit jumps from the end of the tail to the
source. A horizontal and a vertical interior that coincide both continue straight, so the
projected orbit, cut at that transition, obeys the cross rule.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout

open Switch

variable {c : List (List ℕ)} {s : Finset (Fin c.length)} {p : Port c} {j q : ℕ}

private theorem adj {x y : ℕ × ℕ} (h :
    (x.1 = y.1 ∧ (x.2 + 1 = y.2 ∨ y.2 + 1 = x.2)) ∨
    (x.2 = y.2 ∧ (x.1 + 1 = y.1 ∨ y.1 + 1 = x.1))) : Adjacent x y := by
  rcases h with ⟨a, b | b⟩ | ⟨a, b | b⟩
  · exact ⟨1, by decide, Or.inr (Or.inl ⟨rfl, a.symm, b.symm⟩)⟩
  · exact ⟨3, by decide, Or.inr (Or.inr (Or.inr ⟨rfl, a.symm, b⟩))⟩
  · exact ⟨2, by decide, Or.inr (Or.inr (Or.inl ⟨rfl, b.symm, a.symm⟩))⟩
  · exact ⟨0, by decide, Or.inl ⟨rfl, b, a.symm⟩⟩

private theorem gap_step {b : Bool} (h : j < gapLength p.2 b) :
    Adjacent (gapPoint c p b j) (gapPoint c p b (j + 1)) := by
  apply adj
  simp only [gapLength] at h
  simp only [gapPoint, input, column, address]
  split_ifs at * <;> dsimp only <;> omega

private theorem wire_step (h : j < 2 * altitude c p + across c p)
    (hj : address (c := c) p = (0, 0) → j ≠ altitude c p) :
    Adjacent (wirePoint c p j) (wirePoint c p (j + 1)) := by
  have d := across_cases p
  have a := leg_spacing p
  apply adj
  simp only [wirePoint]
  rcases d with ⟨he, hd⟩ | ⟨_, hd, hdir⟩
  · have := hj he
    split_ifs <;> dsimp only <;> omega
  · split_ifs <;> dsimp only <;> omega

private theorem high (p : Port c) : 5 ≤ altitude c p := by
  have := (altitude_bounds p).1
  unfold pitch at this
  omega

private theorem size (b : Port c × Bool) : 4 ≤ span c s b := by
  obtain ⟨p, _ | _⟩ := b
  · rw [span_wire]
    have := high p
    omega
  · rw [span_gap]
    unfold gapLength
    split_ifs <;> decide

private theorem adv_cases (v : Visit c s) :
    ((advance v).1 = v.1 ∧ (advance v).2.val = v.2.val + 1) ∨
    ((advance v).2.val = 0 ∧ 3 ≤ v.2.val) := by
  have h := size (s := s) v.1
  by_cases e : v.2.val + 1 < span c s v.1
  · have he : advance v = ⟨v.1, ⟨v.2.val + 1, e⟩⟩ := by simp only [advance, e, ↓reduceDIte]
    rw [he]
    exact Or.inl ⟨rfl, rfl⟩
  · have he : advance v = ⟨follow c s v.1, ⟨0, span_pos _⟩⟩ := by
      simp only [advance, e, ↓reduceDIte]
    rw [he]
    exact Or.inr ⟨rfl, by omega⟩

private theorem adv_ne (v : Visit c s) : v ≠ advance (advance v) := by
  intro e
  have hv := congrArg (fun u : Visit c s => u.2.val) e
  have h := adv_cases v
  have h' := adv_cases (advance v)
  omega

private theorem local_coords {v : Visit c s} (h : 0 < (advance v).2.val) :
    (advance v).1 = v.1 ∧ (advance v).2.val = v.2.val + 1 :=
  (adv_cases v).resolve_right fun he => (Nat.ne_of_gt h) he.1

private theorem horizontal_pass {v : Visit c s} (hb : (advance v).1.2 = false)
    (h : Horizontal c (advance v).1.1 (advance v).2.val) :
    (project v).1 = (project (advance v)).1 ∧
      (project (advance v)).1 = (project (advance (advance v))).1 := by
  unfold Horizontal at h
  obtain ⟨a, b⟩ := local_coords (v := v) (by omega)
  rw [a] at hb
  rw [b, a] at h
  rw [project_advance (advance v), project_advance, b, a]
  simp only [project, point, hb, Bool.false_eq_true, ↓reduceIte, wirePoint]
  split_ifs <;> dsimp only <;> omega

private theorem vertical_pass {v : Visit c s} (hb : (advance v).1.2 = false)
    (h : Vertical c (advance v).1.1 (advance v).2.val) :
    (project v).1 ≠ (project (advance v)).1 ∧ (project v).2 = (project (advance v)).2 ∧
      (project (advance v)).2 = (project (advance (advance v))).2 := by
  unfold Vertical at h
  obtain ⟨a, b⟩ := local_coords (v := v) (by omega)
  rw [a] at hb
  rw [b, a] at h
  rw [project_advance (advance v), project_advance, b, a]
  have d := across_cases v.1.1
  simp only [project, point, hb, Bool.false_eq_true, ↓reduceIte, wirePoint]
  split_ifs <;> dsimp only <;> omega

private theorem transverse (u v : Visit c s) (hne : u ≠ v)
    (e : project (advance u) = project (advance v)) :
    Straight (project u) (project (advance u)) (project (advance (advance u))) ∧
    ((project u).1 = (project (advance u)).1 ↔ (project v).1 ≠ (project (advance v)).1) := by
  obtain ⟨hu, hv, h⟩ := project_cross (fun he => hne (advance_bijective.1 he)) e
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨Or.inl (horizontal_pass hu a),
      iff_of_true (horizontal_pass hu a).1 (vertical_pass hv b).1⟩
  · exact ⟨Or.inr (vertical_pass hu a).2,
      iff_of_false (vertical_pass hu a).1 (not_not.mpr (horizontal_pass hv b).1)⟩

/-- Taking one incident edge from each of two visits to a common tile cannot give a straight
passage. Both the arriving and the departing edge are allowed at either visit. -/
public theorem not_straight_of_cross {u v : Visit c s} {x y : ℕ × ℕ}
    (hne : u ≠ v) (e : project u = project v)
    (hu : project (advance u) = x ∨ ∃ z, advance z = u ∧ project z = x)
    (hv : project (advance v) = y ∨ ∃ z, advance z = v ∧ project z = y)
    (hx : Adjacent x (project u)) (hy : Adjacent (project u) y) : ¬ Straight x (project u) y := by
  obtain ⟨i, rfl⟩ := advance_bijective.2 u
  obtain ⟨j, rfl⟩ := advance_bijective.2 v
  have side {z : Visit c s} {a : ℕ × ℕ}
      (h : project (advance (advance z)) = a ∨ ∃ w, advance w = advance z ∧ project w = a) :
      a = project (advance (advance z)) ∨ a = project z := by
    rcases h with rfl | ⟨w, hw, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (congrArg _ (advance_bijective.1 hw))
  obtain ⟨a, b, hp⟩ := project_cross hne e
  obtain ⟨_, _, hx'⟩ := hx
  obtain ⟨_, _, hy'⟩ := hy
  unfold Toward at hx' hy'
  unfold Straight
  have e₁ := congrArg Prod.fst e
  have e₂ := congrArg Prod.snd e
  rcases hp with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · have ha := horizontal_pass a hi
    have hb := vertical_pass b hj
    rcases side hu with rfl | rfl <;> rcases side hv with rfl | rfl <;> omega
  · have ha := vertical_pass a hi
    have hb := horizontal_pass b hj
    rcases side hu with rfl | rfl <;> rcases side hv with rfl | rfl <;> omega

private theorem no_reverse (v : Visit c s) (hadj : Adjacent (project v) (project (advance v))) :
    project v ≠ project (advance (advance v)) := by
  intro e
  obtain ⟨u, rfl⟩ := advance_bijective.2 v
  obtain ⟨hu, hv, h⟩ := project_cross (adv_ne (advance u)) e
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · have h₁ := (horizontal_pass hu a).2
    have h₂ := (vertical_pass hv b).1
    exact h₂ (h₁.symm.trans (congrArg Prod.fst e))
  · have h₁ := (vertical_pass hu a).2.2
    have h₂ := (horizontal_pass hv b).1
    have h₃ := h₂.trans (congrArg Prod.fst e.symm)
    obtain ⟨d, _, hd⟩ := hadj
    unfold Toward at hd
    omega

private def cut (hn : 0 < c.length) : Port c := (⟨0, hn⟩, 0)

private theorem cut_altitude (hn : 0 < c.length) : altitude c (cut hn) = height c.length := rfl

private theorem cut_across (hn : 0 < c.length) : across c (cut hn) = 1 := rfl

private def firstVisit (hn : 0 < c.length) (s : Finset (Fin c.length)) : Visit c s :=
  ⟨(cut hn, false), ⟨height c.length + 1, by
    have h := high (cut hn)
    rw [cut_altitude] at h
    rw [span_wire, cut_altitude, cut_across]
    omega⟩⟩

private theorem start_point (hn : 0 < c.length) :
    project (firstVisit hn s) = source (board q c) := by
  rw [source_board hn]
  change wirePoint c (cut hn) (height c.length + 1) = (_, endCol c (cut hn))
  simp [wirePoint, cut_altitude, cut_across, Nat.add_comm]
  omega

private theorem outlet_step (hn : 0 < c.length) :
    Toward (source (board q c)) (outlet (board q c)) (project (advance (firstVisit hn s))) := by
  rw [project_advance, source_board hn]
  change Toward (height c.length + 16, endCol c (cut hn)) 0
    (wirePoint c (cut hn) (height c.length + 1 + 1))
  have h := high (cut hn)
  rw [cut_altitude] at h
  left
  simp [wirePoint, cut_altitude, cut_across]
  omega

private theorem first_unique (hn : 0 < c.length) {v : Visit c s}
    (h : v ≠ firstVisit hn s) : project v ≠ project (firstVisit hn s) := by
  intro e
  have hh := (project_cross h e).2.2
  simp only [Horizontal, Vertical, firstVisit, cut_altitude, cut_across] at hh
  omega

private theorem next_adj (hn : 0 < c.length) (v : Visit c s) (h : advance v ≠ firstVisit hn s) :
    Adjacent (project v) (project (advance v)) := by
  rw [project_advance]
  obtain ⟨⟨p, _ | _⟩, ⟨j, hj⟩⟩ := v
  · have ha := hj
    rw [span_wire] at ha
    refine wire_step (p := p) ha ?_
    intro he e
    have hp : p = cut hn := Prod.ext (Fin.ext (congrArg Prod.fst he))
      (Fin.ext (congrArg Prod.snd he))
    subst p
    rw [cut_altitude] at e
    change j = height c.length at e
    subst j
    apply h
    have ht := high (cut hn)
    rw [cut_altitude] at ht
    have hh : height c.length + 1 < span c s (cut hn, false) := by
      rw [span_wire, cut_altitude, cut_across]
      omega
    simp only [advance, hh, ↓reduceDIte, firstVisit]
  · exact gap_step (p := p) (b := decide (p.1 ∈ s)) hj

/-- For a nonempty family, a single circuit with `q` selected switches gives a solution of
the constructed board. The cut omits the jump from the last visit to the source. -/
public theorem feasible_of_single (hn : 0 < c.length) (hs : Single c s) (hq : s.card = q) :
    PipeManiaFeasible (board q c) := by
  refine feasible_of_cycle _ advance project (firstVisit hn s) advance_bijective
    (advance_single hs) (card_visit hn hq) (start_point hn) ?_ (outlet_step hn)
    (next_adj hn) (fun v h _ => no_reverse v (next_adj hn v h)) transverse
  intro v h
  exact ⟨project_free v, by rw [← start_point (s := s) hn]; exact first_unique hn h⟩

end MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout
