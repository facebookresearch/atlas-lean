/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.GridMap
import Mathlib.Tactic.FinCases

/-!
# The signal tile carrying the cut

The northern boundary of the first crossing contains a single downward
lead and no join. Its first tile is therefore the half turn of a one-arm
signal. The selected position is independent of the input, as required
by the fixed start and finish of the encoder.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Plan

open Tile Crossing

/-- The free input at the top of the first column. -/
def northLead : Tile.Run := ⟨(64, 0), (64, 8)⟩

theorem north_mem (m : Option Bool) : northLead ∈ panel m := by
  apply List.mem_append_left
  unfold leads
  exact List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ List.mem_cons_self))

variable (P : Plan)

def firstEdge : P.Edge :=
  ⟨northLead.shift (origin 0 0), .inl ⟨0, 0, P.height, P.width,
    List.mem_map.mpr ⟨northLead, north_mem _, rfl⟩⟩⟩

noncomputable def firstPort := P.drawing.circuit.terminal (P.firstEdge, false)

private theorem downward (x : P.Edge × Bool) (h : P.drawing.point x = (64, 0)) :
    P.drawing.side x = 2 := by
  obtain ⟨e, b⟩ := x
  have ax := axial e
  have pos : (if b then e.val.b else e.val.a) = ((64, 0) : Point) := h
  have box : 0 ≤ e.val.box.lo.2 ∧
      (e.val.box.lo.2 = 0 → e.val.a.1 = 64 ∧ e.val.b.1 = 64) := by
    rcases e.property with ⟨i, j, -, -, hr⟩ | ⟨i, j, -, -, he⟩
    · have lim := limits hr
      have bound : e.val.box.Has (64, 0) := Tile.Run.end_mem (by
        cases b
        · exact .inl pos.symm
        · exact .inr pos.symm)
      unfold Box.Has at bound
      omega
    rcases he with ⟨-, eq⟩ | ⟨-, eq⟩ <;> rw [eq] <;>
      simp [east, south, origin, Tile.Run.box] <;> omega
  apply Fin.ext
  change Tile.heading (if b then e.val.b else e.val.a) (if !b then e.val.b else e.val.a) = 2
  simp only [Tile.Run.box] at box
  simp only [Tile.Run.axial, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at ax
  cases b <;> simp only [Prod.ext_iff, heading, Bool.false_eq_true, ite_false, ite_true,
    Bool.not_false, Bool.not_true] at pos ⊢ <;> split_ifs <;> first | rfl | omega

/-- The first port is alone at its tile and belongs to a signal. -/
theorem first_spec : P.drawing.site P.firstPort = dilate (64, 0) ∧
    P.drawing.facing P.firstPort = 2 ∧ P.drawing.circuit.kind P.firstPort = false ∧
    P.drawing.circuit.turn P.firstPort = P.firstPort := by
  let x := (P.firstEdge, false)
  have here : P.drawing.point x = (64, 0) := rfl
  refine ⟨P.drawing.end_site x, P.downward x here, ?_, ?_⟩
  · rw [firstPort, (P.drawing.circuit.at_terminal _).1]
    change P.gate (northLead.shift (origin 0 0)).a = false
    rw [(P.local_data 0 0 northLead (north_mem _)).1]
    have h : ∀ m : Option Bool, (gates (layers m)).contains (64, -32) = false := by
      rintro (_ | (_ | _)) <;> decide +kernel
    have clean := h (P.flags 0 0).mask
    simpa [Location.gate, northLead, Prod.ext_iff] using clean
  · rw [firstPort, (P.drawing.circuit.at_terminal _).2]
    apply congrArg P.drawing.circuit.terminal
    change P.drawing.next x = x
    have eq := (P.drawing.geometry x).1
    exact P.drawing.unique eq ((P.downward _ (eq.trans here)).trans (P.downward _ here).symm)

/-- This specific choice of shape fixes the core width and the orientation
used to compute the coordinates of the two endpoints. -/
theorem cut_template : P.drawing.template P.firstPort = ⟨.north, 2⟩ := by
  have one (T : Template) (h : ∀ d, T.used d = true ↔ d = 2) : T = ⟨.north, 2⟩ := by
    rcases T with ⟨m, k⟩
    cases m <;> fin_cases k <;> first | rfl | exfalso; revert h; decide +kernel
  apply one
  intro d
  rw [show (P.drawing.template P.firstPort).used = _ from P.drawing.fits _,
    P.drawing.occupied_iff]
  obtain ⟨-, facing, -, eq⟩ := P.first_spec
  simp [eq, facing]

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Plan
