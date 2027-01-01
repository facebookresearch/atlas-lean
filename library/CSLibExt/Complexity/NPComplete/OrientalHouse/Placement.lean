/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Drawing

/-!
# Positions of the subdivided circuit

A link end occupies the tile at the corresponding wire offset. The two
ends at each internal junction are opposite one another. At the original
junctions the occupied sides have not changed. Thus the tiles, rather than
the names of the links, identify exactly the orbits of the expanded rotation.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Drawing

variable {E : Type} (D : Drawing E)

/-- Position in the array of tiles, not in individual cells. -/
noncomputable def site (x : D.circuit.Port) : Point :=
  (D.run x.1.1).node (D.circuit.wire x.1.1) (x.1.2.val + x.2.toNat)

/-- Forward and backward ends face in the same direction as the respective
ends of the original segment. -/
noncomputable def facing (x : D.circuit.Port) : Fin 4 := D.side (x.1.1, x.2)

theorem opposite (e : E) : D.side (e, true) = D.side (e, false) + 2 := by
  have h := D.axial e
  simp [Tile.Run.axial] at h
  apply Fin.ext
  simp only [side, point, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
    Tile.heading, Fin.val_add]
  split_ifs <;> first | rfl | omega

theorem end_site (d : E × Bool) : D.site (D.circuit.terminal d) = dilate (D.point d) := by
  rcases d with ⟨e, _ | _⟩
  · exact (Tile.Run.node_ends (D.axial e) _).1
  have h := (D.circuit.wire e).range
  change (D.run e).node _ ((D.circuit.wire e).count - 1 + 1) = _
  rw [Nat.sub_add_cancel (by omega)]
  exact (Tile.Run.node_ends (D.axial e) _).2

/-- An internal tile of one segment occurs nowhere else, even as a terminal. -/
theorem interior {e f : E} {k t : ℕ} (hk : 0 < k) (hl : k < (D.run e).pitch)
    (ht : t ≤ (D.run f).pitch) (he : (D.run e).locate k = (D.run f).locate t) :
    e = f ∧ k = t := by
  by_cases eq : e = f
  · subst f
    exact ⟨rfl, (D.run e).locate_inj he⟩
  have := (Tile.Run.meet (D.apart e f eq) (D.axial e) (D.axial f) hl.le ht he).1
  omega

theorem bounds (e : E) (j : ℕ) (hj : j < (D.circuit.wire e).count) :
    let w := D.circuit.wire e
    let r := D.run e
    w.pos r.pitch j < w.pos r.pitch (j + 1) ∧ w.pos r.pitch (j + 1) ≤ r.pitch := by
  let w := D.circuit.wire e
  obtain ⟨-, -, step⟩ := w.positions (Tile.Run.long (D.axial e))
  refine ⟨step j hj, ?_⟩
  have hr := w.range
  have hl := Tile.Run.long (D.axial e)
  change w.pos (D.run e).pitch (j + 1) ≤ (D.run e).pitch
  change j < w.count at hj
  unfold Wire.pos
  split_ifs <;> omega

/-- Identify all ports at a subdivision vertex. -/
theorem at_middle (e : E) (j : ℕ) (hj : j + 1 < (D.circuit.wire e).count)
    (x : D.circuit.Port) (hx : D.site x = (D.run e).node (D.circuit.wire e) (j + 1)) :
    x = (⟨e, ⟨j, by omega⟩⟩, true) ∨ x = (⟨e, ⟨j + 1, hj⟩⟩, false) := by
  obtain ⟨⟨f, ⟨t, ht⟩⟩, b⟩ := x
  obtain ⟨lo, -⟩ := D.bounds e j (by omega)
  obtain ⟨hi, top⟩ := D.bounds e (j + 1) hj
  obtain ⟨first, last⟩ := D.bounds f t ht
  have bound : (D.circuit.wire f).pos (D.run f).pitch (t + b.toNat) ≤ (D.run f).pitch := by
    cases b
    · exact first.le.trans last
    · exact last
  have eq := (D.interior (Nat.zero_le _ |>.trans_lt lo) (hi.trans_le top) bound hx.symm).1
  subst f
  have eq' := Tile.Run.node_inj (D.axial e) (D.circuit.wire e) (j := t + b.toNat)
    (by cases b <;> simp <;> omega) hj.le hx
  cases b
  · right
    change t = j + 1 at eq'
    subst t
    rfl
  · left
    change t + 1 = j + 1 at eq'
    have := Nat.succ.inj eq'
    subst t
    rfl

/-- The ports at an occupied lattice point belong to a single rotation orbit. -/
theorem site_orbit (x y : D.circuit.Port) (h : D.site x = D.site y) :
    (y = x ∨ y = D.circuit.turn x ∨ y = D.circuit.turn (D.circuit.turn x)) ∧
    (D.facing x = D.facing y → x = y) := by
  revert x y
  apply D.circuit.cases
  · intro d
    apply D.circuit.cases
    · intro c he
      rw [end_site, end_site] at he
      have eq : D.point d = D.point c := by
        simp only [dilate, Prod.mk.injEq] at he
        apply Prod.ext <;> omega
      refine ⟨?_, fun hs => congrArg _ (D.unique eq hs)⟩
      simp only [(D.circuit.at_terminal _).2, D.circuit.terminal_injective.eq_iff]
      exact D.all_ends eq
    intro e j hj
    have impossible (he : D.site (D.circuit.terminal d) =
        (D.run e).node (D.circuit.wire e) (j + 1)) : False := by
      let boundary (x : D.circuit.Port) := if x.2 then
        x.1.2.val = (D.circuit.wire x.1.1).count - 1 else x.1.2.val = 0
      have endpt : boundary (D.circuit.terminal d) := by
        rcases d with ⟨_, _ | _⟩ <;> rfl
      rcases D.at_middle e j hj _ he with h | h <;> rw [h] at endpt <;>
        simp [boundary] at endpt
      omega
    exact ⟨fun he => (impossible he).elim, fun he => (impossible he).elim⟩
  intro e j hj
  obtain ⟨a, b, -, -⟩ := D.circuit.internal e j hj
  have ne : D.side (e, true) ≠ D.side (e, false) := by
    rw [D.opposite]
    exact (by decide : ∀ d : Fin 4, d + 2 ≠ d) _
  constructor
  · intro y he
    rcases D.at_middle e j hj y he.symm with rfl | rfl
    · exact ⟨.inl rfl, fun _ => rfl⟩
    · exact ⟨.inr (.inl a.symm), fun h => (ne h).elim⟩
  · intro y he
    rcases D.at_middle e j hj y he.symm with rfl | rfl
    · exact ⟨.inr (.inl b.symm), fun h => (ne h.symm).elim⟩
    · exact ⟨.inl rfl, fun _ => rfl⟩

theorem site_turn (x : D.circuit.Port) : D.site (D.circuit.turn x) = D.site x := by
  revert x
  apply D.circuit.cases
  · intro d
    rw [(D.circuit.at_terminal d).2, end_site, end_site]
    exact congrArg dilate (D.geometry d).1
  intro e j hj
  obtain ⟨a, b, -, -⟩ := D.circuit.internal e j hj
  rw [a, b]
  exact ⟨rfl, rfl⟩

/-- Each occupied side belongs to exactly one link end. -/
theorem site_inj {x y : D.circuit.Port} (hp : D.site x = D.site y)
    (hd : D.facing x = D.facing y) : x = y :=
  (D.site_orbit x y hp).2 hd

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Drawing
