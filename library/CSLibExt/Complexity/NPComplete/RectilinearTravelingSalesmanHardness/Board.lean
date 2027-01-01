/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Panels

/-!
# Assembling facing arms

The constraint and signal panels share their arm labels. Each label joins
two neighboring cells and reverses lane numbers. All even spokes are traversed
toward a constraint and all odd spokes toward their wheel. In particular the
constraint exit must meet the odd spoke of the successor slot.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman

open Passage

variable {X Y A : Type*}

/-- The two families occupy disjoint cells. At each common label the signal
tile is one step outward from the constraint tile and the two arms face each other. -/
public structure Facing (g : Panels X A) (s : Panels Y A) : Prop where
  /-- No shared cell. -/
  apart : ∀ i j, g.cell i ≠ s.cell j
  /-- Position and direction of the matching signal port. -/
  match_arm : ∀ i, s.cell i = g.cell i + step (g.dir i) ∧ s.dir i = g.dir i + 2

namespace Facing

/-- Place the constraint connections and both signal spokes of every slot. -/
@[expose] public def parts (g : Panels X A) (s : Panels Y A) : Passage.Part (A × Fin 5) → Piece
  | (x, none) => g.piece x none
  | (x, some b) => s.piece x (some b)

variable {g : Panels X A} {s : Panels Y A}

private theorem across (h : Facing g s) (x : A × Fin 5) (j k : ℕ) (he : j + k = 9) :
    (g.boundary x j).Tight (s.boundary x k) := by
  obtain ⟨ha, hb⟩ := h.match_arm x.1
  unfold Panels.boundary
  rw [ha, hb]
  exact lane_seam _ _ _ _ he
variable [DecidableEq A]


private theorem within_signal (g : Panels X A) (s : Panels Y A) (x y : A × Fin 5)
    (b d : Bool) (hne : (x, some b) ≠ (y, some d)) (hc : s.cell x.1 = s.cell y.1) :
    (s.piece x (some b)).rot = (s.piece y (some d)).rot ∧
    ∃ meet, (s.piece x (some b)).path.cross (s.piece y (some d)).path meet ∧
      ∀ u v, Piece.Join (Step (gate g.order) (wheels s.order)) (x, some b) u (y, some d) v ↔
        u = (s.piece x (some b)).rev ∧ v = (s.piece y (some d)).rev ∧ meet = true := by
  obtain ⟨i, z, rfl⟩ := s.slot_surj x
  obtain ⟨j, t, rfl⟩ := s.slot_surj y
  have he : i = j := by
    apply s.unique
    change s.cell (s.label ⟨i, z.1⟩) = s.cell (s.label ⟨j, t.1⟩) at hc
    simpa [Panels.cell] using hc
  subst j
  rw [Panels.spoke_slot, Panels.spoke_slot]
  have hzt : (z, b) ≠ (t, d) := by
    rintro e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact hne rfl
  refine ⟨rfl, _, Shape.spoke_cross _ _ _ _ _ hzt, ?_⟩
  intro u v
  cases b <;> cases d <;>
    simp [Piece.Join, Step, Shape.neighbors, Panels.wheels_slot, (s.slot i).injective.eq_iff]
  all_goals simp only [and_left_comm, eq_comm, implies_true]

private theorem within_gate (g : Panels X A) (s : Panels Y A) (x y : A × Fin 5)
    (hne : x ≠ y) (hc : g.cell x.1 = g.cell y.1) :
    (g.piece x none).rot = (g.piece y none).rot ∧
    ∃ meet, (g.piece x none).path.cross (g.piece y none).path meet ∧
      ∀ u v, Piece.Join (Step (gate g.order) (wheels s.order)) (x, none) u (y, none) v ↔
        u = (g.piece x none).rev ∧ v = (g.piece y none).rev ∧ meet = true := by
  obtain ⟨i, z, rfl⟩ := g.slot_surj x
  obtain ⟨j, t, rfl⟩ := g.slot_surj y
  have he : i = j := by
    apply g.unique
    change g.cell (g.label ⟨i, z.1⟩) = g.cell (g.label ⟨j, t.1⟩) at hc
    simpa [Panels.cell] using hc
  subst j
  rw [Panels.bridge_slot, Panels.bridge_slot]
  refine ⟨rfl, false, Shape.bridge_cross _ _ _ (fun h => hne (congrArg (g.slot i) h)), ?_⟩
  simp [Piece.Join, Step]

/-- Two families of facing arms satisfy all the layout conditions for the
three-part passage relation, with the constraint and wheel permutations
induced by the clockwise orders of the two families. -/
public theorem layout (h : Facing g s) :
    Piece.Layout (parts g s) (Step (gate g.order) (wheels s.order)) where
  valid := by
    rintro ⟨x, _ | b⟩
    · exact g.valid _ _
    · exact s.valid _ _
  loopless := by rintro ⟨x, _ | (_ | _)⟩ <;> simp [Step]
  within := by
    rintro ⟨x, _ | b⟩ ⟨y, _ | d⟩ hn he
    · exact within_gate g s x y (fun h => hn (by rw [h])) he
    · exact (h.apart x.1 y.1 he).elim
    · exact (h.apart y.1 x.1 he.symm).elim
    · exact within_signal g s x y b d hn he
  seam := by
    rintro ⟨x, _ | (_ | _)⟩ ⟨y, _ | (_ | _)⟩ hn hj <;> simp only [Step] at hj
    · subst y
      change ((g.piece x none).tip true).Tight ((s.piece (gate g.order x) (some true)).tip (!true))
      rw [Panels.bridge_out, Panels.spoke_out]
      exact h.across _ _ _ (by simp; omega)
    · subst y
      change ((s.piece x (some false)).tip (!false)).Tight ((g.piece x none).tip false)
      rw [Panels.spoke_out, Panels.bridge_in]
      have ht := h.across x (2 * x.2.val + 1) (8 - 2 * x.2.val + false.toNat) (by simp; omega)
      unfold Diamond.Tight rectilinearDist at *
      omega
    · change s.cell x.1 ≠ s.cell y.1 at hn
      rcases hj with rfl | rfl
      · exact (hn rfl).elim
      · exact (hn (s.wheels_cell x).symm).elim
  covered := by
    rintro ⟨x, _ | (_ | _)⟩ (_ | _)
    · exact .inr ⟨(x, some false), true, h.apart _ _, .inr ⟨rfl, rfl, rfl⟩⟩
    · exact .inr ⟨(gate g.order x, some true), false, h.apart _ _, .inl ⟨rfl, rfl, rfl⟩⟩
    · exact .inl (s.spoke_in x false)
    · exact .inr ⟨(x, none), false, (h.apart _ _).symm, .inl ⟨rfl, rfl, rfl⟩⟩
    · exact .inr ⟨((gate g.order).symm x, none), true, (h.apart _ _).symm,
        .inr ⟨rfl, rfl, ((gate g.order).apply_symm_apply x).symm⟩⟩
    · exact .inl (s.spoke_in x true)

end Facing

end MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman
