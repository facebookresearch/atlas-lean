/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Ports

/-!
# Local checks for the wires of a switch drawing

The two types of straight label point towards or away from a seed. To check
that the labels force every wire it suffices to check successive edges: a
closed cycle consisting of one type alone cannot occur, since every cycle
of the reference permutation contains a receiver. Conversely, the labels
explain each clue for either choice of the switches.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Net.Ports

open Equiv Perm

variable {A B : Type} [DecidableEq A] {N : Net A} {i : OrientalHouseInstance}
  {P : N.Ports i B}

/-- An oriented seed on the reference wiring, including its two exterior edges. -/
structure Site (P : N.Ports i B) where
  u : Frame
  t : Seed i u
  enter : MovesInDirection (P.base.symm t.f) t.f u.n
  chain : P.base t.f = t.a ∧ P.base t.a = t.b ∧ P.base t.b = t.c ∧ P.base t.c = t.d ∧
    P.base t.d = t.k ∧ P.base t.k = t.h ∧ P.base t.h = t.g
  leave : MovesInDirection t.g (P.base t.g) u.s
  fixed : P.Fixed (P.base.symm t.f) ∧ P.Fixed t.f ∧ P.Fixed t.a ∧ P.Fixed t.b ∧
    P.Fixed t.c ∧ P.Fixed t.d ∧ P.Fixed t.k ∧ P.Fixed t.h ∧ P.Fixed t.g

namespace Site

variable (q : Site P) {x : Cell i}

/-- The eight cells of this seed in order of traversal. -/
def Contains (x : Cell i) : Prop :=
  x = q.t.f ∨ x = q.t.a ∨ x = q.t.b ∨ x = q.t.c ∨ x = q.t.d ∨ x = q.t.k ∨ x = q.t.h ∨ x = q.t.g

theorem entryEdge (r : Trace i) : r.uses (P.base.symm q.t.f, q.t.f) ∧
    (entry i (P.base.symm q.t.f)).1 ≠ (entry i q.t.f).1 := by
  have e := q.enter.rev
  rw [show back q.u.n = q.u.s by have := q.u.rotation; unfold back; grind] at e
  obtain ⟨-, -, -, -, -, -, -, rim, -⟩ := q.t.outside
  exact ⟨(q.t.wires r _ _ q.enter q.leave .refl .refl).1, (rim _ e).symm⟩

theorem exitEdge (r : Trace i) : r.uses (q.t.g, P.base q.t.g) ∧
    (entry i q.t.g).1 ≠ (entry i (P.base q.t.g)).1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, rim, -⟩ := q.t.outside
  exact ⟨(q.t.wires r _ _ q.enter q.leave .refl .refl).2, rim _ q.leave⟩

theorem forced (h : q.Contains x) : (∃ d, MovesInDirection x (P.base x) d) ∧
    ∀ r : Trace i, r.time x + 1 = r.time (P.base x) := by
  obtain ⟨ha, hb, hc, hd, hf, hg, hh, hk⟩ := q.t.marks
  obtain ⟨fab, fbc, fcd⟩ := q.t.top
  obtain ⟨-, fgh, fhk⟩ := q.t.bottom
  obtain ⟨faf, -, -, fdk⟩ := q.t.down
  obtain ⟨efa, eab, ebc, ecd, edk, ekh, ehg⟩ := q.chain
  have mfa := faf.rev
  have mkh := fhk.rev
  have mhg := fgh.rev
  have rot := q.u.rotation
  rw [show back q.u.s = q.u.n by unfold back; grind] at mfa
  rw [show back q.u.e = q.u.w by unfold back; grind] at mkh mhg
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [efa]
    exact ⟨⟨_, mfa⟩, fun r => (r.follow mfa hf.2.1).mp (q.t.forced r).2.1⟩
  · rw [eab]
    exact ⟨⟨_, fab⟩, fun r => (r.follow fab ha.2.1).mp (q.t.forced r).2.2.1⟩
  · rw [ebc]
    exact ⟨⟨_, fbc⟩, fun r => (r.follow fbc hb.2.1).mp (q.t.forced r).2.2.2.1⟩
  · rw [ecd]
    exact ⟨⟨_, fcd⟩, fun r => (r.follow fcd hc.2.1).mp (q.t.forced r).2.2.2.2.1⟩
  · rw [edk]
    exact ⟨⟨_, fdk⟩, fun r => (r.follow fdk hd.2.1).mp (q.t.forced r).2.2.2.2.2.1⟩
  · rw [ekh]
    exact ⟨⟨_, mkh⟩, fun r => (r.follow mkh hk.2.1).mp (q.t.forced r).2.2.2.2.2.2.1⟩
  · rw [ehg]
    exact ⟨⟨_, mhg⟩, fun r => (r.follow mhg hh.2.1).mp (q.t.forced r).2.2.2.2.2.2.2.1⟩
  · exact ⟨⟨_, q.leave⟩, fun r => (q.exitEdge r).1⟩

theorem explains (g : Cell i → Cell i) (hi : Function.Injective g)
    (hg : ∀ x, P.Fixed x → g x = P.base x) (h : q.Contains x) : Explains g x := by
  obtain ⟨ha, hb, hc, hd, hf, hg', hh, hk⟩ := q.t.marks
  obtain ⟨af, bf, cf, df, gf, hf'⟩ := q.t.labels
  obtain ⟨-, -, -, -, -, -, dk, fs, -, gs, -, -, ko⟩ := q.t.outside
  obtain ⟨fp, ff, fa, fb, fc, fd, fk, fh, fg⟩ := q.fixed
  obtain ⟨efa, eab, ebc, ecd, edk, ekh, ehg⟩ := q.chain
  have m₁ := q.enter.rev
  have m₂ := q.t.bottom.2.2.rev
  have rot := q.u.rotation
  rw [show back q.u.n = q.u.s by unfold back; grind] at m₁
  rw [show back q.u.e = q.u.w by unfold back; grind] at m₂
  have m₃ := q.t.down.2.2.2
  have ldk := dk _ m₃
  have i₁ := entered hi hf.1 ((hg _ fp).trans (P.base.apply_symm_apply _)) (fs _ m₁).symm q.enter
  have i₂ := i₁.next hi ha.1 ((hg _ ff).trans efa) af.symm
  have i₃ := i₂.next hi hb.1 ((hg _ fa).trans eab) (af.trans bf.symm)
  have i₄ := i₃.next hi hc.1 ((hg _ fb).trans ebc) (bf.trans cf.symm)
  have i₅ := i₄.next hi hd.1 ((hg _ fc).trans ecd) (cf.trans df.symm)
  have o₁ := exited hd.2.1 ((hg _ fd).trans edk) ldk m₃
  have o₂ := o₁.prev hc.2.1 ((hg _ fc).trans ecd) (cf.trans df.symm)
  have o₃ := o₂.prev hb.2.1 ((hg _ fb).trans ebc) (bf.trans cf.symm)
  have o₄ := o₃.prev ha.2.1 ((hg _ fa).trans eab) (af.trans bf.symm)
  have o₅ := o₄.prev hf.2.1 ((hg _ ff).trans efa) af.symm
  have ik := entered hi hk.1 ((hg _ fd).trans edk) ldk m₃
  have ih := entered hi hh.1 ((hg _ fk).trans ekh) (ko _ _ m₂) m₂
  have ig := ih.next hi hg'.1 ((hg _ fh).trans ehg) (hf'.trans gf.symm)
  have og := exited hg'.2.1 (hg _ fg) (gs _ q.leave) q.leave
  have oh := og.prev hh.2.1 ((hg _ fh).trans ehg) (hf'.trans gf.symm)
  have yesIn {z d} (m : Marked (i := i) z d) (e : Entered g z d) : Explains g z := by
    obtain ⟨p, hp, ok⟩ := e
    exact ⟨p, hp, .inl (by rw [m.2.2.1]; exact ok)⟩
  have yesOut {z d} (m : Marked (i := i) z d) (e : Exited g z d) : Explains g z := by
    obtain ⟨p, hp, ok⟩ := e
    exact ⟨p, hp, .inr (by rw [m.2.2.1]; exact ok)⟩
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact yesOut hf o₅
  · exact yesOut ha o₄
  · exact yesIn hb i₃
  · exact yesIn hc i₄
  · exact yesIn hd i₅
  · exact yesIn hk ik
  · exact yesOut hh oh
  · exact yesIn hg' ig

end Site

/-- A local test on the labels, the cut, and the steps of the reference wiring.
`pre` and `post` classify labels on either side of the seeds. -/
structure Wires (P : N.Ports i B) where
  wf : WellFormed i
  cut : MovesInDirection P.start (P.base P.start) (entry i P.start).2
  pre : ℕ → Prop
  post : ℕ → Prop
  stopIn (j) : ¬ pre (entry i (P.edges.send j)).1
  stopOut (j) : ¬ post (entry i (P.edges.recv j)).1
  before (x) : pre (entry i x).1 →
    Inward (x, P.base x) (P.base.symm x, x) ∧
    (pre (entry i (P.base x)).1 ∨ ∃ q : Site P, P.base x = q.t.f)
  after (x) : post (entry i x).1 →
    Outward (P.base.symm x, x) (x, P.base x) ∧
    (post (entry i (P.base.symm x)).1 ∨ P.base.symm x = P.start ∨
      ∃ q : Site P, P.base.symm x = q.t.g)
  cells (x) : P.Fixed x → (∀ j, x ≠ P.edges.send j) → x ≠ P.start → x ≠ P.finish →
    pre (entry i x).1 ∨ post (entry i x).1 ∨ ∃ q : Site P, q.Contains x
  edges (x) : P.Fixed x → x ≠ P.finish → x = P.start ∨ pre (entry i (P.base x)).1 ∨
    post (entry i x).1 ∨ ∃ q : Site P, P.base x = q.t.f ∨ q.Contains x
  blank : (entry i P.finish).2 = 0

namespace Wires

variable (W : Wires P)

private lemma hits [Finite B] (P : N.Ports i B) (x : Cell i) :
    ∃ j, P.base.SameCycle (P.edges.recv j) x := by
  rcases P.edges.total x with ⟨w, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · obtain ⟨j, path⟩ := P.seams.reaches P.forest P.rooted w
    refine ⟨j, ?_⟩
    induction path with
    | here => exact sameCycle_apply_right.mp (by rw [P.edges.enter])
    | step hn _ ih => exact sameCycle_apply_right.mp (by rw [P.edges.along _ hn]; exact ih)
  · exact ⟨j, .rfl⟩
  · exact ⟨j, by simpa only [P.edges.pair, Perm.one_apply] using
      (SameCycle.refl P.base (P.edges.recv j)).apply_right⟩

include W

private lemma cutEdge (r : Trace i) : r.uses (P.start, P.base P.start) ∧
    (entry i P.start).1 ≠ (entry i (P.base P.start)).1 := by
  obtain ⟨-, -, -, -, -, -, -, -, ne, singleton⟩ := W.wf
  have different (y) (ny : coords y ≠ i.1) (e : (entry i P.start).1 = (entry i y).1) :=
    ny ((singleton _ _ e).1 P.first)
  have step := r.cut (a := (P.start, P.base P.start)) P.first (P.first ▸ ne) W.cut different .refl
  have ns : coords (P.base P.start) ≠ i.1 := by
    intro hs
    have h := (r.start hs).1
    change r.time P.start + 1 = r.time (P.base P.start) at step
    omega
  exact ⟨step, different _ ns⟩

private lemma toward [Finite B] (r : Trace i) (x : Cell i) (hx : W.pre (entry i (P.base x)).1) :
    r.uses (x, P.base x) := by
  suffices ∃ a : Cell i × Cell i, r.uses a ∧ (entry i a.1).1 ≠ (entry i a.2).1 ∧
      Relation.ReflTransGen Inward a (x, P.base x) by
    obtain ⟨a, hu, hn, chain⟩ := this
    exact r.inward hu hn chain
  obtain ⟨j, hj⟩ := hits P x
  obtain ⟨n, rfl⟩ := hj.inv.exists_nat_pow_eq
  clear hj
  induction n with
  | zero =>
    rw [pow_zero, Perm.one_apply, P.edges.pair, Perm.one_apply] at hx
    exact (W.stopIn j hx).elim
  | succ n ih =>
    have eq (y) : P.base (P.base⁻¹ y) = y := P.base.apply_symm_apply y
    rw [pow_succ', Perm.mul_apply, eq] at hx ⊢
    obtain ⟨e, h | ⟨q, h⟩⟩ := W.before _ hx
    · obtain ⟨a, hu, hn, chain⟩ := ih h
      exact ⟨a, hu, hn, chain.tail e⟩
    · obtain ⟨hu, hn⟩ := q.entryEdge r
      rw [← h, symm_apply_apply] at hu hn
      exact ⟨_, hu, hn, .single e⟩

private lemma away [Finite B] (r : Trace i) (x : Cell i) (hx : W.post (entry i x).1) :
    r.uses (x, P.base x) := by
  suffices ∃ a : Cell i × Cell i, r.uses a ∧ (entry i a.1).1 ≠ (entry i a.2).1 ∧
      Relation.ReflTransGen Outward a (x, P.base x) by
    obtain ⟨a, hu, hn, chain⟩ := this
    exact r.outward hu hn chain
  obtain ⟨j, hj⟩ := hits P x
  obtain ⟨n, rfl⟩ := hj.exists_nat_pow_eq
  clear hj
  induction n with
  | zero => exact (W.stopOut j hx).elim
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply] at hx ⊢
    obtain ⟨e, h⟩ := W.after _ hx
    rw [symm_apply_apply] at e h
    rcases h with h | h | ⟨q, h⟩
    · obtain ⟨a, hu, hn, chain⟩ := ih h
      exact ⟨a, hu, hn, chain.tail e⟩
    · rw [h] at e ⊢
      exact ⟨_, (W.cutEdge r).1, (W.cutEdge r).2, .single e⟩
    · rw [h] at e ⊢
      exact ⟨_, (q.exitEdge r).1, (q.exitEdge r).2, .single e⟩

/-- The reference edges except for the cut and the variable dominoes are forced. -/
theorem forced [Finite B] (r : Trace i) (x : Cell i) (h : P.Fixed x) (hn : x ≠ P.finish) :
    r.time x + 1 = r.time (P.base x) := by
  rcases W.edges x h hn with rfl | hp | hp | ⟨q, he | he⟩
  · exact (W.cutEdge r).1
  · exact W.toward r x hp
  · exact W.away r x hp
  · have hu := (q.entryEdge r).1
    rw [← he, symm_apply_apply] at hu
    exact hu
  · exact (q.forced he).2 r

private lemma explains (g : Cell i → Cell i) (hi : Function.Injective g)
    (hg : ∀ x, P.Fixed x → g x = P.base x) (x : Cell i) (h : P.Fixed x)
    (hs : ∀ j, x ≠ P.edges.send j) (hm : (entry i x).2 ≠ 0) : Explains g x := by
  by_cases hx : x = P.start
  · subst x
    obtain ⟨-, -, -, -, -, -, -, -, ne, singleton⟩ := W.wf
    have hd : (entry i P.start).1 ≠ (entry i (P.base P.start)).1 := by
      intro he
      have hh := ((singleton _ _ he).1 P.first).trans P.first.symm
      have ht := W.cut
      unfold coords at hh
      have h₁ := congrArg Prod.fst hh
      have h₂ := congrArg Prod.snd hh
      dsimp only at h₁ h₂
      unfold MovesInDirection at ht
      omega
    obtain ⟨p, hp, hh⟩ := exited (P.first ▸ ne : coords P.start ≠ i.2.1) (hg _ h) hd W.cut
    exact ⟨p, hp, .inr hh⟩
  have hz : x ≠ P.finish := fun he => hm (he ▸ W.blank)
  rcases W.cells x h hs hx hz with hp | hp | ⟨q, hq⟩
  · refine ⟨fun y => (entry i y).1 = (entry i x).1, rfl, .inl ?_⟩
    intro y hy
    have py : W.pre (entry i y).1 := hy ▸ hp
    obtain ⟨-, hw, m, -⟩ := (W.before y py).1
    have mark := hw.marked (x := y) rfl
    refine ⟨mark.1, fun z hz => ?_⟩
    have hf : P.Fixed (P.base.symm y) := by
      intro j hj
      have e : y = P.edges.send j := (P.base.apply_symm_apply y).symm.trans
        ((congrArg P.base hj).trans (P.edges.pair j))
      exact W.stopIn j (e ▸ py)
    have eq := hi (hz.trans ((hg _ hf).trans (P.base.apply_symm_apply _)).symm)
    split
    · exact Eq.trans (by assumption) hy
    rw [eq, (hw.marked (x := x) hy.symm).2.2.1]
    exact m
  · refine ⟨fun y => (entry i y).1 = (entry i x).1, rfl, .inr ?_⟩
    intro y hy
    have py : W.post (entry i y).1 := hy ▸ hp
    obtain ⟨-, hw, m, -⟩ := (W.after y py).1
    have hf : P.Fixed y := fun j e => W.stopOut j (e ▸ py)
    refine ⟨(hw.marked (x := y) rfl).2.1, ?_⟩
    split
    · exact Eq.trans (by assumption) hy
    rw [hg _ hf, (hw.marked (x := x) hy.symm).2.2.1]
    exact m
  · exact q.explains g hi hg hq

/-- A finite switch drawing satisfying the local wire checks has a solution
precisely when the underlying incidence network admits an exact-one assignment. -/
theorem feasible_iff [Finite A] [Finite B] :
    OrientalHouseFeasible i ↔ ∃ v, N.Consistent v ∧ N.Exact v := by
  constructor
  · rintro ⟨s, z, hs, hz, p, hp, hr⟩
    obtain ⟨r, -⟩ := exists_trace hs hz p hp hr
    exact P.sound r (W.forced r)
  rintro ⟨v, hv, he⟩
  refine P.complete ?_ W.explains hv he
  intro x h hn
  rcases W.edges x h hn with rfl | hp | hp | ⟨q, he | he⟩
  · exact ⟨_, W.cut⟩
  · have m : MovesInDirection (P.base.symm (P.base x)) (P.base x) _ :=
      (W.before _ hp).1.2.2.1
    rw [symm_apply_apply] at m
    exact ⟨_, m⟩
  · exact ⟨_, (W.after _ hp).1.2.2.1⟩
  · have m := q.enter
    rw [← he, symm_apply_apply] at m
    exact ⟨_, m⟩
  · exact (q.forced he).1

end Wires

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Net.Ports
