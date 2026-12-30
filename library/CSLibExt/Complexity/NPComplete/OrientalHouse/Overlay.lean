/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Seats
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Connectors
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Packet
public import CSLibExt.Complexity.NPComplete.OrientalHouse.ExteriorTransfer
public import CSLibExt.Complexity.NPComplete.OrientalHouse.PortWalk

/-!
# Overlay of the core and exterior fragments

Each occupied tile is either an original or inserted vertex, or lies
strictly inside a link. In the latter case orient a five-track spacer
vertically or horizontally. Only signal tiles contain holes. Each hole
is exactly one placed switch rectangle.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Plan

open Tile Block Connectors

variable (P : Plan)

abbrev Arm := P.drawing.circuit.expand.Arm
abbrev Jack := PortWalk.Port (len P)
abbrev Space := Σ a : P.Arm, {k : ℕ // 0 < k ∧ k < len P a}
abbrev Face := (Σ g : Bool, P.drawing.Station g) ⊕ P.Space
abbrev Chunk := P.drawing.Hub ⊕ P.Face

/-- Global tile address of an exterior fragment. -/
noncomputable def tileOf : P.Face → Point
  | .inl ⟨_, s⟩ => s.val
  | .inr ⟨a, k⟩ => tile P a k.val

/-- A straight spacer uses the vertical drawing, rotated for horizontal links. -/
noncomputable def form : P.Face → Template
  | .inl ⟨_, s⟩ => P.drawing.template (P.drawing.rep s)
  | .inr ⟨a, _⟩ => ⟨.straight, if dir P a = 0 ∨ dir P a = 2 then 0 else 1⟩

def mode : P.Face → Option Bool
  | .inl ⟨g, _⟩ => some (!g)
  | .inr _ => none

noncomputable def exterior (u : P.Face) := ExteriorTransfer.piece (P.form u).shape (P.mode u)
noncomputable def home (h : P.drawing.Hub) : P.Face := .inl ⟨false, P.station h⟩

/-- The cut is made in just one main switch. -/
noncomputable def slit (h : P.drawing.Hub) :=
  (P.drawing.wheel h).cut (decide ((P.station h).val = dilate (64, 0)))

noncomputable def fragment : P.Chunk → Sewing
  | .inl h => Core.sewing (P.span h) (P.slit h)
  | .inr u => P.exterior u

theorem covered (u) : P.OnBoard (P.tileOf u) := by
  rcases u with ⟨g, v⟩ | ⟨a, k⟩
  · have on := P.site_bound (P.drawing.rep v)
    rw [(P.drawing.rep_spec _).1] at on
    exact on
  exact (geometry P a).2.2.2.2.2 _ k.property.2.le

theorem inject : Function.Injective P.tileOf := by
  have ne (g) (v : P.drawing.Station g) (z : P.Space) : v.val ≠ tile P z.1 z.2.val := by
    rw [← (P.drawing.rep_spec v).1]
    exact (Connectors.unique P _ _ z.2.property.1 z.2.property.2).1 _
  rintro (⟨g, v⟩ | a) (⟨k, w⟩ | b) he
  · change v.val = w.val at he
    have eq := ((P.drawing.rep_spec v).1.trans he).trans (P.drawing.rep_spec w).1.symm
    obtain ⟨j, hj⟩ := P.drawing.port_all _ _ eq
    have h := P.drawing.port_kind (P.drawing.rep w) j
    rw [hj, (P.drawing.rep_spec _).2, (P.drawing.rep_spec _).2] at h
    subst k
    rw [show v = w from Subtype.ext he]
  · exact (ne g v b he).elim
  · exact (ne k w a he.symm).elim
  obtain ⟨a, i⟩ := a
  obtain ⟨b, j⟩ := b
  obtain ⟨rfl, e⟩ := (Connectors.unique P a i.val i.property.1 i.property.2).2
    b j.val j.property.1 j.property.2 he
  rw [show i = j from Subtype.ext e]

theorem sq (u) {p} (h : (P.exterior u).white p) : square.Has p := by
  rcases u with ⟨_, _⟩ | _
  · exact h.1
  exact h

theorem excluded (u) {p} (h : (P.exterior u).white p) {a : P.drawing.Hub}
    {q} (hq : Core.Inside (P.span a) q) :
    put (P.tileOf u) (P.form u).turn p ≠ P.atBlock a q := by
  intro he
  obtain ⟨-, ht, hp⟩ := P.placed a hq
  rw [← he, index_put _ _ _ (P.sq _ h)] at ht
  have home : u = P.home a := P.inject ht
  subst u
  rw [← he] at hp
  have e : p = (P.drawing.wheel a).origin + q :=
    (local_put _ _ _ (P.sq _ h)).symm.trans hp
  have hh : ¬Hole (P.form (P.home a)).shape true p := h.2
  apply hh
  apply Wheel.hole.mpr
  refine ⟨_, P.drawing.wheel_mem a, ?_⟩
  rw [e, add_sub_cancel_left, P.drawing.width]
  exact hq

theorem white_ext (u) {p} (h : (P.exterior u).white p) :
    P.white (put (P.tileOf u) (P.form u).turn p) := by
  refine ⟨?_, ?_⟩
  · rw [in_grid, index_put _ _ _ (P.sq u h)]
    exact P.covered u
  rintro ⟨a, k, e⟩
  exact P.excluded u h (a := a) (q := (k.val, 0)) (by unfold Core.Inside; omega) e

theorem ext_or_core (u) {p} (hp : square.Has p) : (P.exterior u).white p ∨
    ∃ a, u = P.home a ∧ Core.Inside (P.span a) (p - (P.drawing.wheel a).origin) := by
  rcases u with ⟨(_ | _), v⟩ | z
  · let m := (P.drawing.template (P.drawing.rep v)).shape
    by_cases hole : Hole m true p
    · obtain ⟨W, mem, inside⟩ := Wheel.hole.mp hole
      obtain ⟨a, he, rfl⟩ := P.drawing.wheel_exists v W mem
      rw [P.drawing.width] at inside
      exact .inr ⟨a, congrArg (fun w => Sum.inl (Sigma.mk false w)) he.symm, inside⟩
    exact .inl ⟨hp, hole⟩
  · exact .inl ⟨hp, fun h => Bool.false_ne_true h.1⟩
  exact .inl hp

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Plan
