/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.OrientalHouse.Seed

/-!
# Propagation along a straight wire

On a line of cells marked with the same arrow, a visit that entered in another direction
has to exit in the marked direction. Dually, a visit exiting in a different direction must
have entered in the marked direction. A path cannot change direction within the visit, since
that would repeat a cell.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

variable {i : OrientalHouseInstance} {x y z : Cell i} {d l : ℕ}

/-- All cells of label `l` have clue `d`, are internal, and can meet only along its axis. -/
structure Straight (i : OrientalHouseInstance) (l d : ℕ) : Prop where
  marked {x : Cell i} : (entry i x).1 = l → Marked x d
  axis {x y : Cell i} {e : ℕ} : (entry i x).1 = l → (entry i y).1 = l → MovesInDirection x y e →
    e = d ∨ e = back d

namespace Straight

variable (w : Straight i l d) (r : Trace i)
include w

theorem forward {x : Cell i} (hx : (entry i x).1 = l) (h : (r.v x).first ≠ d) :
    (r.v x).depart = d := by
  obtain ⟨_, hx', he, hd⟩ := w.marked hx
  have hx0 : (entry i x).2 ≠ 0 := he ▸ hd
  have hout := r.clue x hx0
  rw [he] at hout
  obtain ⟨y, hy⟩ := r.next x hx'
  by_cases hxy : (entry i x).1 = (entry i y).1
  · have ly := hxy.symm.trans hx
    obtain ⟨hy₁, hy₂, -, -⟩ := w.marked ly
    have hfirst := (r.join hy hxy).1
    rcases w.axis hx ly (r.step hy).1 with hdir | hdir
    · exact hdir
    · have ih := forward ly (hfirst ▸ h)
      have hn := r.no_return hy₁ hy₂
      rw [← (r.step hy).2, hdir, back_back] at hn
      exact (hn ih).elim
  · exact ((r.cross hy hxy).1).symm.trans (hout.resolve_left h)
termination_by r.size - r.time x
decreasing_by have := r.bound y; omega

theorem backward {x : Cell i} (hx : (entry i x).1 = l) (h : (r.v x).last ≠ d) :
    (r.v x).arrive = d := by
  obtain ⟨hx', _, he, hd⟩ := w.marked hx
  have hx0 : (entry i x).2 ≠ 0 := he ▸ hd
  have hin := r.clue x hx0
  rw [he] at hin
  obtain ⟨y, hy⟩ := r.prev x hx'
  by_cases hxy : (entry i y).1 = (entry i x).1
  · have ly := hxy.trans hx
    obtain ⟨hy₁, hy₂, -, -⟩ := w.marked ly
    have hlast := (r.join hy hxy).2
    rcases w.axis ly hx (r.step hy).1 with hdir | hdir
    · exact (r.step hy).2.symm.trans hdir
    · have ih := backward ly (hlast.symm ▸ h)
      have hn := r.no_return hy₁ hy₂
      rw [ih] at hn
      exact (hn hdir).elim
  · exact ((r.cross hy hxy).2).symm.trans (hin.resolve_right h)
termination_by r.time x
decreasing_by omega

end Straight

/-- Two successive edges on the part of a wire after its seed. The common cell
is marked in the outgoing direction, and entry from a different label is a turn. -/
def Outward (a b : Cell i × Cell i) : Prop :=
  a.2 = b.1 ∧ Straight i (entry i a.2).1 (entry i a.2).2 ∧
  MovesInDirection a.2 b.2 (entry i a.2).2 ∧
  ((entry i a.1).1 ≠ (entry i a.2).1 → ¬ MovesInDirection a.1 a.2 (entry i a.2).2)

/-- Two edges traced back from the seed. The common cell is marked in
the incoming direction, and departure to a different label is a turn. -/
def Inward (a b : Cell i × Cell i) : Prop :=
  a.1 = b.2 ∧ Straight i (entry i a.1).1 (entry i a.1).2 ∧
  MovesInDirection b.1 a.1 (entry i a.1).2 ∧
  ((entry i a.1).1 ≠ (entry i a.2).1 → ¬ MovesInDirection a.1 a.2 (entry i a.1).2)

namespace Trace

variable (r : Trace i)

/-- An edge traversed by this trace. -/
def uses (a : Cell i × Cell i) : Prop := r.time a.1 + 1 = r.time a.2

/-- If a trace uses a boundary edge, every outward edge reached by the
straight and turning rules is also used. -/
theorem outward {a b : Cell i × Cell i} (ha : r.uses a)
    (h : (entry i a.1).1 ≠ (entry i a.2).1) (path : Relation.ReflTransGen Outward a b) :
    r.uses b := by
  suffices r.uses b ∧ ((entry i b.1).1 = (entry i b.2).1 →
      (r.v b.2).first ≠ (entry i b.2).2) from this.1
  induction path with
  | refl => exact ⟨ha, fun e => (h e).elim⟩
  | @tail p q _ hstep ih =>
    obtain ⟨he, hw, hm, ht⟩ := hstep
    have hd : (r.v p.2).first ≠ (entry i p.2).2 := by
      by_cases hh : (entry i p.1).1 = (entry i p.2).1
      · exact ih.2 hh
      rw [(r.cross ih.1 hh).2, ← (r.step ih.1).2]
      exact fun e => ht hh (e ▸ (r.step ih.1).1)
    have hq := (r.follow hm (hw.marked rfl).2.1).mp (hw.forward r rfl hd)
    rw [he] at hq
    refine ⟨hq, fun hl => ?_⟩
    have hl' : (entry i q.2).1 = (entry i p.2).1 := by rw [he, hl]
    rw [← (r.join hq hl).1, ← he, (hw.marked hl').2.2.1]
    exact hd

/-- The backward analogue of `Trace.outward`, from a boundary edge
towards the source of the wire. -/
theorem inward {a b : Cell i × Cell i} (ha : r.uses a)
    (h : (entry i a.1).1 ≠ (entry i a.2).1) (path : Relation.ReflTransGen Inward a b) :
    r.uses b := by
  suffices r.uses b ∧ ((entry i b.1).1 = (entry i b.2).1 →
      (r.v b.1).last ≠ (entry i b.1).2) from this.1
  induction path with
  | refl => exact ⟨ha, fun e => (h e).elim⟩
  | @tail p q _ hstep ih =>
    obtain ⟨he, hw, hm, ht⟩ := hstep
    have hd : (r.v p.1).last ≠ (entry i p.1).2 := by
      by_cases hh : (entry i p.1).1 = (entry i p.2).1
      · exact ih.2 hh
      rw [(r.cross ih.1 hh).1]
      exact fun e => ht hh (e ▸ (r.step ih.1).1)
    have hq := (r.precede hm (hw.marked rfl).1).mp (hw.backward r rfl hd)
    rw [he] at hq
    refine ⟨hq, fun hl => ?_⟩
    have hl' : (entry i q.1).1 = (entry i p.1).1 := by rwa [he]
    rw [(r.join hq hl).2, ← he, (hw.marked hl').2.2.1]
    exact hd

/-- At a cut, the singleton start's arrow forces its first step. This
starts a new outward wire independently of the missing finish-to-start arc. -/
theorem cut {a b : Cell i × Cell i} (hs : coords a.1 = i.1)
    (hne : coords a.1 ≠ i.2.1) (hd : MovesInDirection a.1 a.2 (entry i a.1).2)
    (hr : ∀ y, coords y ≠ i.1 → (entry i a.1).1 ≠ (entry i y).1)
    (path : Relation.ReflTransGen Outward a b) : r.uses b := by
  obtain ⟨y, hy⟩ := r.next a.1 hne
  have hxy := hr y (fun he => by have := (r.start he).1; omega)
  have h₀ := (r.start hs).2
  have h₁ := r.clue a.1 (by have := hd.bounds; omega)
  rw [h₀, (r.cross hy hxy).1] at h₁
  have e := hd.unique (show MovesInDirection a.1 y (entry i a.1).2 from
    (h₁.resolve_left (by have := hd.bounds; omega)) ▸ (r.step hy).1)
  apply r.outward _ _ path
  · change r.time a.1 + 1 = r.time a.2
    rwa [e]
  · rwa [e]

end Trace

/-- The two exterior edges of a seed start the backward and forward
propagation, including when the corresponding chain of turns is empty. -/
theorem Seed.wires {u : Frame} (t : Seed i u) (r : Trace i)
    (before after : Cell i) (hin : MovesInDirection before t.f u.n)
    (hout : MovesInDirection t.g after u.s) {a b : Cell i × Cell i}
    (left : Relation.ReflTransGen Inward (before, t.f) a)
    (right : Relation.ReflTransGen Outward (t.g, after) b) :
    r.uses a ∧ r.uses b := by
  obtain ⟨h₁, -, -, -, -, -, -, -, h₂⟩ := t.forced r
  obtain ⟨-, -, -, -, hf, hg, -, -⟩ := t.marks
  obtain ⟨-, -, -, -, -, -, -, hfs, -, hgs, -⟩ := t.outside
  have hns : back u.n = u.s := by have := u.rotation; unfold back; grind
  have hm := hin.rev
  rw [hns] at hm
  exact ⟨r.inward (a := (before, t.f)) ((r.precede hin hf.1).mp h₁) (hfs _ hm).symm left,
    r.outward (a := (t.g, after)) ((r.follow hout hg.2.1).mp h₂)
      (hgs _ hout) right⟩

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
