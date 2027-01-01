/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.GridSeams
public import CSLibExt.Complexity.NPComplete.OrientalHouse.BlankTrees
public import CSLibExt.Complexity.NPComplete.OrientalHouse.RotatedInk
public import CSLibExt.Complexity.NPComplete.OrientalHouse.LayerMap
import Mathlib.Tactic.FinCases

/-!
# The forest on the full drawing

The attachments on blank tiles are local to each crossing. They give
exactly the extra bonds needed for a rooted forest and do not affect the
internal steps at any switch. The ranked port walk then gives the cyclic
order of the marks in the whole drawing.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

open Tile Block

def Location.live (l : Location) (p : Point) := ∃ T s, l.Placed p T s

namespace Plan

variable (P : Plan)

/-- Properties of the additional edges, in local and global coordinates. -/
structure Filled (P : Plan) (edge : Point → Fin 4 → Prop) : Prop where
  good : P.GraftRule edge
  localEdge {i j} (hi : i < P.rows) (hj : j < P.cols) (p d) (hp : Within (index p)) :
    edge (move i j + p) d ↔ BlankTrees.touch (P.flags i j).live p d
  filler : ∃ f, ContourTransfer.Filler (P.mat (P.full edge)).seams
    (fun b => index b.val ∈ Set.range P.tileOf) f

theorem fill : ∃ edge, P.Filled edge := by
  have rim (p d) (hp : P.InGrid p) (clear : BlankTrees.Clear p d) : P.white p := by
    rcases clear with e | e <;> exact P.rim_white p d hp e
  obtain ⟨edge, near, safe, filler⟩ := BlankTrees.attach P P.anchor P.unfilled rim
  have good : P.GraftRule edge := by
    intro p d h
    obtain ⟨a, b, c, r⟩ := safe p d h
    exact ⟨a, b, c, fun on => (r on).2⟩
  refine ⟨edge, good, ?_, filler _ ?_⟩
  · intro i j hi hj p d hp
    refine near i j hi hj _ ?_ p d hp
    intro v hv
    constructor
    · rintro ⟨T, s, here⟩
      obtain ⟨u, e, -⟩ := (P.patch_face hi hj hv T s).mp here
      exact ⟨u, e⟩
    rintro ⟨u, e⟩
    exact ⟨_, _, (P.patch_face hi hj hv _ _).mpr ⟨u, e, rfl, rfl⟩⟩
  intro b off d
  exact (P.opened edge good (b, d)).trans (or_iff_right (mt (P.live_side (b, d)) off))

variable (edge : Point → Fin 4 → Prop)

private theorem near_core (h) {p} (hp : Core.Inside (P.span h) p) (d : Fin 4) :
    index (P.atBlock h p + delta d) = (P.station h).val := by
  have m := P.margin h hp
  rw [P.rotate_add]
  generalize (P.drawing.wheel h).origin + p = q at m ⊢
  generalize P.angle h = a
  fin_cases a <;> fin_cases d <;>
    simp [index, put, center, spin, delta, Prod.ext_iff] <;> omega

/-- Every core side except the named outlets keeps its old successor. -/
theorem keeps_core (good : P.GraftRule edge) : RotatedInk.Preserves P (P.full edge) := by
  intro h x away
  let S := P.mat (P.full edge)
  let D := P.parts emptyBond
  let y := D.corner (.inl h) x
  have w := P.joins edge good
  have old : S.exchange y = D.across y := by
    by_cases key : y ∈ Set.range P.jackSide
    · obtain ⟨k, e⟩ := key
      obtain ⟨t, eq, rfl⟩ := (P.packet emptyBond (.inl h)).exactAt x k e.symm
      change x = Core.stop (P.span_bounds h).2 (P.slit h) t at eq
      rcases t with ⟨j, _ | _⟩
      · rw [← e]
        exact (w.paired _).2.2.trans (w.paired _).2.1.symm
      exact (away j eq).elim
    have on : index y.1.val ∈ Set.range P.tileOf := ⟨P.home h, (P.placed h x.1.property.1).2.1.symm⟩
    apply w.rest y on _ key
    change index (S.exchange y).1.val ∈ Set.range P.tileOf
    by_cases a : S.Used y.1 y.2
    · rw [show S.exchange y = _ from S.cross a]
      exact ⟨P.home h, (P.near_core h x.1.property.1 y.2).symm⟩
    rw [show S.exchange y = y from S.fixed a]
    exact on
  have eq : S.seams.contour y = D.closed.contour y :=
    congrArg (fun z : P.Corner => (z.1, finRotate 4 z.2)) old
  exact eq.trans (D.contour (.inl h) x)

open Classical in
theorem labels (hf : P.Filled edge) :
    let S := P.mat (P.full edge)
    let mk := P.mark (P.full edge)
    S.seams.Forest ∧ S.seams.Rooted mk ∧
      Nonempty (Orbit.OrderLabels S.seams.contour mk P.drawing.circuit.expand.net.circles) := by
  intro S mk
  let N := P.drawing.circuit.expand.net
  let tag : P.Arm × Net.Track → P.Jack := PortWalk.Port.mark
  obtain ⟨f, hfiller⟩ := hf.filler
  obtain ⟨all, next, level, parent, cap, low⟩ := PortWalk.order N (Connectors.len P) P.length_pos
  obtain ⟨r, joined⟩ := ContourTransfer.ranked (P.joins edge hf.good) level parent cap low f
    hfiller tag (by intro a b e; exact PortWalk.Port.mark.inj e) N.circles all next
  have eq : mk = P.jackSide ∘ tag := funext fun j => (P.mark_stub emptyBond j).symm
  rw [eq]
  exact ContourTransfer.glue _ _ _ _ _ _ _ _ _ r joined

end Plan

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
