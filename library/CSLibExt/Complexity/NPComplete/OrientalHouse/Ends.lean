/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Stubs
import Mathlib.Tactic.FinCases

/-!
# Facing sides of the open links

Read a named side as a block position and a direction. The two sides on
a tile seam lie on opposite rims with opposite clockwise offsets. Each
core outlet and its mouth are one step apart in the same signal frame.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Plan

open Tile Block PortTags Connectors ExteriorTransfer Net

variable (P : Plan) (bond : Point → Point → Prop)

noncomputable def side (k : P.Jack) := ((P.stub bond k).1.val, (P.stub bond k).2)

theorem outside (u t) : P.side bond (P.key ⟨.inr u, t⟩) =
    (put (P.tileOf u) (P.form u).turn (P.contact u t),
      (P.form u).turn + portSide (P.contact u t)) := by
  rw [side, stub_key]
  exact Prod.ext (congrArg (put _ _) (P.location u t).1)
    (congrArg ((P.form u).turn + ·) (P.location u t).2.1)

private theorem terminalSide (T : Template) (i : T.Index) (k : Fin 5) (b : Bool) :
    T.turn + portSide (terminal (centers T.shape)[i] (if b then coord k else -coord k)) =
      T.bearing i := by
  rcases T with ⟨m, d⟩
  unfold Template.bearing
  apply congrArg (d + ·)
  cases m <;> revert d i k b <;> decide +kernel

theorem side_signal (v : P.drawing.Station false) (i : (P.drawing.template (P.drawing.rep v)).Index)
    (k : Fin 5) : let a := P.drawing.addresses false ⟨v, i⟩
    P.side bond (.jack a k ⟨0, P.length_pos a⟩ false) =
      (put (tile P a 0) 0 (rimBlock (dir P a) (-coord k)), dir P a) := by
  intro a
  let T := P.drawing.template (P.drawing.rep v)
  have e : dir P a = T.bearing i := (P.drawing.address_site v i).2
  have site : tile P a 0 = v.val := (geometry P a).2.1.trans (P.drawing.address_site v i).1
  rw [site, e]
  refine (P.outside bond (.inl ⟨false, v⟩) (i, .inr k)).trans ?_
  exact Prod.ext (T.contact v.val i (-coord k)) (terminalSide T i k false)

theorem side_gate (v : P.drawing.Station true) (i : (P.drawing.template (P.drawing.rep v)).Index)
    (k : Fin 5) : let a := P.drawing.addresses true ⟨v, i⟩
    P.side bond (.jack a k (P.last a) true) =
      (put (tile P a (len P a)) 0 (rimBlock (dir P a + 2) (coord k)), dir P a + 2) := by
  intro a
  let T := P.drawing.template (P.drawing.rep v)
  have e : dir P a + 2 = T.bearing i :=
    (geometry P a).2.2.2.1.symm.trans (P.drawing.address_site v i).2
  have site : tile P a (len P a) = v.val :=
    (geometry P a).2.2.1.trans (P.drawing.address_site v i).1
  rw [site, e]
  refine (P.outside bond (.inl ⟨true, v⟩) (i, k)).trans ?_
  exact Prod.ext (T.contact v.val i (coord k)) (terminalSide T i k true)

private theorem rimTurn (v : Point) (d e : Fin 4) (t : ℤ) :
    put v d (rimBlock e t) = put v 0 (rimBlock (d + e) t) := by
  fin_cases d <;> fin_cases e <;> simp [rimBlock, put, spin]

private theorem spacer_side (z : P.Space) (k : Fin 5) (b : Bool) :
    let d := if b then dir P z.1 + 2 else dir P z.1
    P.side bond (P.key ⟨.inr (.inr z), (b, k)⟩) =
      (put (tile P z.1 z.2.val) 0 (rimBlock d (if b then coord k else -coord k)), d) := by
  refine (P.outside bond (.inr z) (b, k)).trans ?_
  change (put (tile P z.1 z.2.val) (P.form (.inr z)).turn (straightPoint (P.axis z) (b, k)),
    (P.form (.inr z)).turn + portSide (straightPoint (P.axis z) (b, k))) = _
  unfold straightPoint
  rw [rimTurn, PortTags.rim]
  cases b <;> simp [axis, ← add_assoc]

theorem jack (a k i b) : let d := if b = true then dir P a + 2 else dir P a
    P.side bond (.jack a k i b) =
      (put (tile P a (i.val + b.toNat)) 0 (rimBlock d (if b then coord k else -coord k)), d) := by
  cases b
  · by_cases h : i.val = 0
    · obtain ⟨⟨v, j⟩, rfl⟩ := (P.drawing.addresses false).surjective a
      rw [show i = ⟨0, P.length_pos _⟩ from Fin.ext h]
      exact P.side_signal bond v j k
    exact P.spacer_side bond ⟨a, ⟨i.val, by omega⟩⟩ k false
  by_cases h : i.val + 1 < len P a
  · exact P.spacer_side bond ⟨a, ⟨i.val + 1, by omega⟩⟩ k true
  obtain ⟨⟨v, j⟩, rfl⟩ := (P.drawing.addresses true).surjective a
  rw [show i = P.last _ from Fin.ext (by dsimp only [last]; omega)]
  have last (a) : (P.last a).val + true.toNat = len P a := by
    have := P.length_pos a
    change len P a - 1 + 1 = _
    omega
  rw [last]
  exact P.side_gate bond v j k

theorem mark_stub (j) : P.stub bond (.mark j) = P.mark bond j := by
  obtain ⟨⟨h, i⟩, rfl⟩ := P.numbering.surjective j
  rw [mark_slot]
  exact P.stub_key bond (.inl h) (i, false)

theorem outlet_stub (h) (j : Fin (2 * P.span h)) : P.side bond (.outlet (P.numbering ⟨h, j⟩)) =
    (P.atBlock h (Core.outlet j, -29), P.angle h) := by
  let read (x : (P.mat bond).White × Fin 4) := (x.1.val, x.2)
  refine (congrArg read (P.stub_key bond (.inl h) (j, true))).trans ?_
  exact Prod.ext (congrArg (P.atBlock h) (Core.ends (P.span_bounds h).2 j).2.2)
    (add_zero (P.angle h))

private theorem atMouth (v : P.drawing.Station false)
    (i : (P.drawing.template (P.drawing.rep v)).Index) (t : Track) :
    let T := P.drawing.template (P.drawing.rep v)
    P.side bond (.mouth (P.drawing.addresses false ⟨v, i⟩, t)) =
      (put v.val T.turn (mouth T.shape i t), T.turn + 2) := by
  intro T
  refine (P.outside bond (.inl ⟨false, v⟩) (i, .inl t)).trans ?_
  exact Prod.ext rfl (congrArg (T.turn + ·) (PortTags.inside T.shape i t))

private theorem mainMouth (m : Shape) (j : Fin (2 * (2 * (centers m).length))) :
    mouth m (mainSlot id j).1 (mainSlot id j).2 =
      (wheelAt m none).origin + (Core.outlet j, -30) := by
  cases m <;> revert j <;> decide +kernel

private theorem auxMouth (m : Shape) (i : Idx m) (b : Bool) (j : Fin 2) :
    let z : Idx m × Track := if b then
      if j = 0 then (i, .after) else (finRotate _ i, .east)
      else if j = 0 then (i, .west) else (i, .before)
    mouth m z.1 z.2 = (wheelAt m (some (i, b))).origin + (Core.outlet (w := 1) j, -30) := by
  cases m <;> revert i b j <;> decide +kernel

theorem mouth_stub (h) (j : Fin (2 * P.span h)) : P.side bond (.mouth (P.numbering ⟨h, j⟩)) =
    (P.atBlock h (Core.outlet j, -30), P.angle h + 2) := by
  rw [P.rotate_add]
  rcases h with v | ⟨a, b⟩
  · let T := P.drawing.template (P.drawing.rep v)
    change Fin (2 * (2 * (centers T.shape).length)) at j
    refine (P.atMouth bond v (mainSlot id j).1 (mainSlot id j).2).trans ?_
    exact Prod.ext (congrArg (put v.val T.turn) (mainMouth T.shape j)) rfl
  obtain ⟨⟨v, i⟩, rfl⟩ := (P.drawing.addresses false).surjective a
  let T := P.drawing.template (P.drawing.rep v)
  let A := fun i : T.Index => P.drawing.addresses false ⟨v, i⟩
  let N := P.drawing.circuit.expand.net
  have e : N.sig (A i) = A (finRotate _ i) := by
    have step := P.drawing.arms_next (P.drawing.rep v) i
    rw [(P.drawing.rep_spec v).2] at step
    exact step.symm
  change Fin 2 at j
  have pack := congrArg (fun z : Σ v : P.drawing.Station false,
      (P.drawing.template (P.drawing.rep v)).Index =>
    (⟨z.1, some (z.2, b)⟩ : Σ u : P.drawing.Station false,
      Option ((P.drawing.template (P.drawing.rep u)).Index × Bool)))
    ((P.drawing.addresses false).symm_apply_apply ⟨v, i⟩)
  change P.side bond (.mouth (N.gapSlot (A i) b j)) =
    (put (P.station (.inr (A i, b))).val (P.angle (.inr (A i, b)))
      ((P.drawing.wheel (.inr (A i, b))).origin + (Core.outlet (w := 1) j, -30)),
      P.angle (.inr (A i, b)) + 2)
  unfold angle station Drawing.wheel
  rw [show P.drawing.chair (.inr (A i, b)) = ⟨v, some (i, b)⟩ from pack]
  let z : T.Index × Track := if b then
      if j = 0 then (i, .after) else (finRotate _ i, .east)
      else if j = 0 then (i, .west) else (i, .before)
  have tag : N.gapSlot (A i) b j = (A z.1, z.2) := by
    cases b <;> fin_cases j <;> first | rfl | exact Prod.ext e rfl
  rw [tag]
  exact (P.atMouth bond v z.1 z.2).trans
    (Prod.ext (congrArg (put v.val T.turn) (auxMouth T.shape i b j)) rfl)

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Plan
