/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Spacers
import Mathlib.Tactic.FinCases

/-!
# Choosing the rotated template at a port

The nonempty proper subsets of four directions are rotations of the
four arm configurations. Enumerate their bearings in the order of the
centers of the drawing. Subdivision does not change this order at a
terminal and adds only pairs of opposite bearings elsewhere.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

namespace Tile

/-- A canonical arm shape and its clockwise quarter turns. -/
structure Template where
  shape : Shape
  turn : Fin 4

namespace Template

variable (T : Template)

/-- Index of an arm, in the order of the lane centers of the template. -/
abbrev Index := Fin (centers T.shape).length

def bearing (i : T.Index) : Fin 4 :=
  let c := (centers T.shape)[i]
  T.turn + if c < 0 then 3 else if c > 0 then 1 else 0

def used (d : Fin 4) : Bool := decide (∃ i : T.Index, T.bearing i = d)

/-- At most three arms, with no repeated bearings and no skipped clockwise turns. -/
theorem order : (1 ≤ (centers T.shape).length ∧ (centers T.shape).length ≤ 3) ∧
    (∀ i j, T.bearing i = T.bearing j → i = j) ∧
    ∀ i, T.bearing (finRotate _ i) = around T.used (T.bearing i) := by
  rcases T with ⟨m, k⟩
  cases m <;> revert k <;> decide +kernel

/-- One representative of every rotation of a nonempty, nonsaturated mask. -/
theorem covers (m : Fin 4 → Bool) (live : ∃ d, m d = true) (gap : ∃ d, m d = false) :
    ∃ t : Template, t.used = m := by
  have check : ∀ a b c d : Bool, let f := ![a, b, c, d]
      (∃ i, f i = true) → (∃ i, f i = false) →
      ∃ s ∈ [Shape.north, .corner, .straight, .three], ∃ k : Fin 4,
        ∀ i, (Template.mk s k).used i = f i := by decide +kernel
  have he : ![m 0, m 1, m 2, m 3] = m := by funext i; fin_cases i <;> rfl
  have h := check (m 0) (m 1) (m 2) (m 3)
  rw [he] at h
  obtain ⟨s, -, k, e⟩ := h live gap
  exact ⟨⟨s, k⟩, funext e⟩

/-- Choose the same representative whenever the direction masks agree. -/
noncomputable def pick (m : Fin 4 → Bool) : Template := by
  classical
  exact if h : ∃ t : Template, t.used = m then h.choose else ⟨.north, 0⟩

end Template

end Tile

namespace Drawing

variable {E : Type} (D : Drawing E)

/-- The occupied sides at a tile, including the newly inserted nodes. -/
noncomputable def occupied (p : Point) (d : Fin 4) : Bool := by
  classical
  exact decide (∃ x : D.circuit.Port, D.site x = p ∧ D.facing x = d)

theorem occupied_iff (x : D.circuit.Port) (d : Fin 4) : D.occupied (D.site x) d = true ↔
    d = D.facing x ∨ d = D.facing (D.circuit.turn x) ∨
      d = D.facing (D.circuit.turn (D.circuit.turn x)) := by
  classical
  rw [occupied, decide_eq_true_eq]
  constructor
  · rintro ⟨y, h, rfl⟩
    rcases (D.site_orbit x y h.symm).1 with rfl | rfl | rfl <;> simp
  rintro (rfl | rfl | rfl)
  · exact ⟨x, rfl, rfl⟩
  · exact ⟨_, D.site_turn x, rfl⟩
  · exact ⟨_, (D.site_turn _).trans (D.site_turn x), rfl⟩

private theorem terminal_mask (d : E × Bool) :
    D.occupied (D.site (D.circuit.terminal d)) = D.mask (D.point d) := by
  funext k
  rw [Bool.eq_iff_iff, occupied_iff, D.mask_iff, (D.circuit.at_terminal _).2,
    (D.circuit.at_terminal _).2]
  change (k = D.side d ∨ k = D.side (D.next d) ∨ k = D.side (D.next (D.next d))) ↔ _
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨d, rfl, rfl⟩
    · exact ⟨_, (D.geometry d).1, rfl⟩
    · exact ⟨_, (D.geometry _).1.trans (D.geometry d).1, rfl⟩
  rintro ⟨y, h, rfl⟩
  rcases D.all_ends h.symm with rfl | rfl | rfl <;> simp

/-- At every expanded node the order in the circuit is the order seen
by a clockwise walk. -/
theorem rotation (x : D.circuit.Port) :
    (∃ d, D.occupied (D.site x) d = false) ∧
    D.facing (D.circuit.turn x) = around (D.occupied (D.site x)) (D.facing x) := by
  have two (a : D.circuit.Port) (h : D.circuit.turn (D.circuit.turn a) = a)
      (opp : D.facing (D.circuit.turn a) = D.facing a + 2) :
      (∃ d, D.occupied (D.site a) d = false) ∧
        D.facing (D.circuit.turn a) = around (D.occupied (D.site a)) (D.facing a) := by
    have free : D.occupied (D.site a) (D.facing a + 1) = false := by
      rw [Bool.eq_false_iff, ne_eq, D.occupied_iff, h, opp]
      exact (by decide : ∀ i : Fin 4, ¬ (i + 1 = i ∨ i + 1 = i + 2 ∨ i + 1 = i)) _
    have full : D.occupied (D.site a) (D.facing a + 2) = true :=
      (D.occupied_iff ..).mpr (.inr (.inl opp.symm))
    exact ⟨⟨_, free⟩, by simp [around, free, full, opp]⟩
  revert x
  apply D.circuit.cases
  · intro d
    rw [D.terminal_mask, (D.circuit.at_terminal _).2]
    exact ⟨D.missing _, (D.geometry d).2⟩
  intro e j hj
  obtain ⟨a, b, -, -⟩ := D.circuit.internal e j hj
  constructor
  · apply two _ (by rw [a, b])
    rw [a]
    change D.side (e, false) = D.side (e, true) + 2
    rw [D.opposite]
    exact (by decide : ∀ i : Fin 4, i = i + 2 + 2) _
  · apply two _ (by rw [b, a])
    rw [b]
    exact D.opposite e

theorem fits (x : D.circuit.Port) : (Tile.Template.pick (D.occupied (D.site x))).used =
    D.occupied (D.site x) := by
  have live : ∃ d, D.occupied (D.site x) d = true :=
    ⟨_, (D.occupied_iff ..).mpr (.inl rfl)⟩
  have h := Tile.Template.covers _ live (D.rotation x).1
  rw [Tile.Template.pick, dite_eq_left h]
  exact h.choose_spec

end Drawing

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
