/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Regions
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Auxiliary

/-!
# Switches on the contours of an incidence network

Use the permutation that pairs each receiver with its own sender as the
reference wiring. All changes of setting take place at receivers. Read the
actual settings of the main switches as a consistent Boolean assignment and
those of the gap switches as a set of transpositions.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

open Equiv Perm

namespace Net

open Track

variable {A : Type} (N : Net A)

/-- The next slot around a switch, including the two gap switches of each arm. -/
def advance : A × Track → A × Track
  | (a, right) => (a, center)
  | (a, center) => (a, left)
  | (a, left) => (a, dummy)
  | (a, dummy) => (N.sig a, right)
  | (a, west) => (a, before)
  | (a, before) => (a, west)
  | (a, after) => (N.sig a, east)
  | (a, east) => (N.sig.symm a, after)

lemma advance_ne (j : A × Track) : N.advance j ≠ j := by
  obtain ⟨a, k⟩ := j
  cases k <;> simp [advance]

variable [DecidableEq A]

/-- Every local switch has either its own slot or the next slot as destination. -/
theorem dest {v : A → Bool} (hv : N.Consistent v) (s : Finset (A × Bool)) (j) :
    (N.aux s * N.main hv) j = j ∨ (N.aux s * N.main hv) j = N.advance j := by
  change N.exchange s (N.main hv j) = j ∨ N.exchange s (N.main hv j) = N.advance j
  obtain ⟨a, k⟩ := j
  cases k <;> cases h : v a <;> simp [h, main, exchange, advance] <;> tauto

/-- For a finite network, if adjacent slots agree on whether to advance, the resulting
pairing comes from a consistent assignment and a set of gap switches. -/
theorem read_settings [Finite A] (on : A × Track → Bool)
    (h : ∀ j, on (N.advance j) = on j) :
    ∃ (v : A → Bool) (hv : N.Consistent v) (s : Finset (A × Bool)),
      ∀ j, (N.aux s * N.main hv) j = if on j then N.advance j else j := by
  let _ := Fintype.ofFinite A
  let v (a : A) := on (a, right)
  have h₁ (a : A) : on (a, center) = v a := h (a, right)
  have h₂ (a : A) : on (a, left) = v a := (h (a, center)).trans (h₁ a)
  have h₃ (a : A) : on (a, dummy) = v a := (h (a, left)).trans (h₂ a)
  have hv : N.Consistent v := fun a => (h (a, dummy)).trans (h₃ a)
  let s := Finset.univ.filter fun p : A × Bool => on (p.1, if p.2 then after else before)
  refine ⟨v, hv, s, ?_⟩
  rintro ⟨a, k⟩
  change N.exchange s (N.main hv (a, k)) = _
  have h₄ : on (a, west) = on (a, before) := h (a, before)
  have h₅ : on (a, east) = on (N.sig.symm a, after) := (h (a, east)).symm
  have h₆ : on (a, right) = v a := rfl
  cases k <;> simp only [advance, main, h₁, h₂, h₃, h₄, h₅, h₆] <;>
    split_ifs <;> simp_all [exchange, s]

end Net

variable {i : OrientalHouseInstance} {x y z : Cell i} {d : ℕ}

/-- A specified incoming boundary step explains an arrow anywhere on
its side of the visit, by following predecessors. -/
def Entered (f : Cell i → Cell i) (x : Cell i) (d : ℕ) : Prop :=
  ∃ p : Cell i → Prop, p x ∧ ∀ y, p y → coords y ≠ i.1 ∧ ∀ z, f z = y →
    if (entry i z).1 = (entry i y).1 then p z else MovesInDirection z y d

/-- The forward analogue of `Entered`. -/
def Exited (f : Cell i → Cell i) (x : Cell i) (d : ℕ) : Prop :=
  ∃ p : Cell i → Prop, p x ∧ ∀ y, p y → coords y ≠ i.2.1 ∧
    if (entry i (f y)).1 = (entry i y).1 then p (f y) else MovesInDirection y (f y) d

variable {f : Cell i → Cell i}

theorem entered (hi : Function.Injective f) (nx : coords x ≠ i.1) (hy : f y = x)
    (hl : (entry i y).1 ≠ (entry i x).1) (m : MovesInDirection y x d) : Entered f x d := by
  refine ⟨(· = x), rfl, ?_⟩
  rintro _ rfl
  refine ⟨nx, fun z hz => ?_⟩
  rw [hi (hz.trans hy.symm), ite_eq_right hl]
  exact m

theorem exited (nx : coords x ≠ i.2.1) (hy : f x = y)
    (hl : (entry i x).1 ≠ (entry i y).1) (m : MovesInDirection x y d) : Exited f x d := by
  refine ⟨(· = x), rfl, ?_⟩
  rintro _ rfl
  exact ⟨nx, by rw [hy, ite_eq_right hl.symm]; exact m⟩

theorem Entered.next (h : Entered f x d) (hi : Function.Injective f) (ny : coords y ≠ i.1)
    (hy : f x = y) (hl : (entry i x).1 = (entry i y).1) : Entered f y d := by
  obtain ⟨p, hx, hp⟩ := h
  refine ⟨fun z => z = y ∨ p z, .inl rfl, ?_⟩
  rintro z (rfl | hz)
  · refine ⟨ny, fun w hw => ?_⟩
    rw [hi (hw.trans hy.symm), ite_eq_left hl]
    exact .inr hx
  refine ⟨(hp z hz).1, fun w hw => ?_⟩
  have ht := (hp z hz).2 w hw
  split_ifs at ht ⊢
  · exact .inr ht
  · exact ht

theorem Exited.prev (h : Exited f y d) (nx : coords x ≠ i.2.1) (hy : f x = y)
    (hl : (entry i x).1 = (entry i y).1) : Exited f x d := by
  obtain ⟨p, hy', hp⟩ := h
  refine ⟨fun z => z = x ∨ p z, .inl rfl, ?_⟩
  rintro z (rfl | hz)
  · refine ⟨nx, ?_⟩
    rw [hy, ite_eq_left hl.symm]
    exact .inr hy'
  refine ⟨(hp z hz).1, ?_⟩
  have ht := (hp z hz).2
  split_ifs at ht ⊢
  · exact .inr ht
  · exact ht

theorem Covered.explains {a b : ℕ} (h : Covered (entry i x).2 a b) (ha : Entered f x a)
    (hb : Exited f x b) (hd : (entry i x).2 ≠ 0) : Explains f x := by
  rcases h.resolve_left hd with rfl | rfl
  · obtain ⟨p, hx, hp⟩ := ha
    exact ⟨p, hx, .inl hp⟩
  · obtain ⟨p, hx, hp⟩ := hb
    exact ⟨p, hx, .inr hp⟩

namespace Net

open Switch

variable {A B : Type} [DecidableEq A] (N : Net A)

/-- A physical chart at a particular switch. Slots follow `advance` in
the chart's clockwise order. The two spokes at every slot cross labels
and point in the prescribed directions. Receivers have no sending neighbor
on a different switch. -/
structure Chart (i : OrientalHouseInstance) (base : Perm (Cell i))
    (recv send : A × Track → Cell i) where
  frame : Frame
  width : ℕ
  hub : Hub i frame width
  slot : Fin (2 * width) → A × Track
  next (k) : slot (finRotate _ k) = N.advance (slot k)
  sinkAt (k) : recv (slot k) = hub.recv k
  sourceAt (k) : send (slot k) = hub.send k
  entryAt (k) : (entry i (base.symm (hub.recv k))).1 ≠ (entry i (hub.recv k)).1 ∧
    MovesInDirection (base.symm (hub.recv k)) (hub.recv k) (incoming frame k)
  exitAt (k) : (entry i (hub.send k)).1 ≠ (entry i (base (hub.send k))).1 ∧
    MovesInDirection (hub.send k) (base (hub.send k)) (outgoing frame k)
  isolated (k j d) : MovesInDirection (hub.recv k) (send j) d → ∃ l, send j = hub.send l

/-- Reference wiring with one cut and a chart covering every port. -/
structure Ports (i : OrientalHouseInstance) (B : Type) where
  seams : Seams B
  forest : seams.Forest
  mark : A × Track → B × Fin 4
  rooted : seams.Rooted mark
  labels : Orbit.OrderLabels seams.contour mark N.circles
  base : Perm (Cell i)
  edges : Orbit.Detours seams.contour mark 1 base
  charts (j) : ∃ H : N.Chart i base edges.recv edges.send, j ∈ Set.range H.slot
  start : Cell i
  finish : Cell i
  first : coords start = i.1
  last : coords finish = i.2.1
  close : base finish = start
  outside (j) : start ≠ edges.recv j ∧ start ≠ edges.send j ∧
    finish ≠ edges.recv j ∧ finish ≠ edges.send j

namespace Ports

variable {N} (P : N.Ports i B)

/-- Cells other than the receivers of switches. -/
def Fixed (x : Cell i) := ∀ j, x ≠ P.edges.recv j

/-- The successor on the entire board after changing the switch settings. -/
noncomputable def wire (turn : Perm (A × Track)) (x : Cell i) : Cell i := by
  classical
  exact if h : ∃ j, x = P.edges.recv j then P.edges.send (turn h.choose) else P.base x

variable (turn : Perm (A × Track))

theorem fixed (hx : P.Fixed x) : P.wire turn x = P.base x := by
  exact dite_eq_right (fun ⟨j, e⟩ => hx j e)

theorem paired (j) : P.wire turn (P.edges.recv j) = P.edges.send (turn j) := by
  classical
  have h : ∃ k, P.edges.recv j = P.edges.recv k := ⟨j, rfl⟩
  have eq : j = h.choose := P.edges.injective (show P.edges.send j = P.edges.send h.choose from
    (P.edges.pair j).symm.trans ((congrArg P.base h.choose_spec).trans (P.edges.pair _)))
  unfold wire
  rw [dite_eq_left h]
  exact congrArg (fun k => P.edges.send (turn k)) eq.symm

/-- For a finite drawing, contraction preserves and reflects the single-orbit
condition for the switched board and its slot permutation. -/
theorem contract [Finite B] : OneOrbit (P.wire turn) ↔ OneOrbit (turn * N.circles) := by
  have fixedOf {x : Cell i} (h : ∀ j, P.base x ≠ P.edges.send j) : P.Fixed x := by
    rintro j rfl
    exact h j (P.edges.pair j)
  have D : Orbit.Detours P.seams.contour P.mark turn (P.wire turn) := by
    refine ⟨P.edges.white, P.edges.recv, P.edges.send, P.edges.injective, P.edges.disjoint,
      P.edges.separate, P.edges.total, ?_, ?_, P.paired turn, ?_⟩
    · intro x hx
      rw [P.fixed turn (fixedOf (by rw [P.edges.along x hx]; exact P.edges.separate _))]
      exact P.edges.along x hx
    · intro j
      rw [P.fixed turn (fixedOf (by rw [P.edges.enter]; exact P.edges.disjoint _))]
      exact P.edges.enter j
    · intro j
      rw [P.fixed turn (fun k => (P.edges.disjoint k j).symm)]
      exact P.edges.leave j
  exact D.contract P.labels (P.seams.reaches P.forest P.rooted)

/-- The fixed wires force both spokes at every chart. -/
theorem spokes (r : Trace i) (h : ∀ x, P.Fixed x → x ≠ P.finish → r.time x + 1 = r.time (P.base x))
    (H : N.Chart i P.base P.edges.recv P.edges.send) : Spokes H.hub r := by
  have pred (y : Cell i) (ns : P.start ≠ y) (ny : ∀ j, y ≠ P.edges.send j) :
      r.time (P.base.symm y) + 1 = r.time y := by
    rw [← P.base.apply_symm_apply y] at ns ny
    rw [← P.base.apply_symm_apply y]
    simp only [symm_apply_apply]
    apply h
    · intro j hj
      exact ny j (by rw [hj]; exact P.edges.pair j)
    · intro he
      exact ns (by rw [he, P.close])
  constructor
  · intro j
    refine ⟨_, pred _ ?_ ?_, H.entryAt j⟩
    · rw [← H.sinkAt]; exact (P.outside _).1
    · rw [← H.sinkAt]; exact P.edges.disjoint _
  · intro j
    refine ⟨_, h _ ?_ ?_, H.exitAt j⟩
    · rw [← H.sourceAt]; exact fun k => (P.edges.disjoint k _).symm
    · rw [← H.sourceAt]; exact (P.outside _).2.2.2.symm
  · intro j y d m hy
    by_cases hs : P.start = y
    · exact .inl (hs ▸ P.first)
    have ny (k) : y ≠ P.edges.send k := by
      rintro rfl
      obtain ⟨l, hl⟩ := H.isolated j k d m
      exact hy l hl
    refine .inr ⟨_, ?_, pred y hs ny⟩
    intro he
    rw [← H.sinkAt] at he
    exact ny _ ((P.base.apply_symm_apply y).symm.trans
      ((congrArg P.base he).trans (P.edges.pair _)))

/-- If the trace agrees with the fixed wires, reading its switch settings
gives an exact-one assignment of the finite incidence network. -/
theorem sound [Finite A] [Finite B] (r : Trace i)
    (h : ∀ x, P.Fixed x → x ≠ P.finish → r.time x + 1 = r.time (P.base x)) :
    ∃ v, N.Consistent v ∧ N.Exact v := by
  let on (j) := decide (r.time (P.edges.recv j) + 1 ≠ r.time (P.edges.send j))
  have localStep (j) : on (N.advance j) = on j ∧ r.time (P.edges.recv j) + 1 =
      r.time (P.edges.send (if on j then N.advance j else j)) := by
    obtain ⟨H, k, rfl⟩ := P.charts j
    obtain ⟨b, hb⟩ := Switch.forced H.hub r (P.spokes r h H)
    have mode (l) : on (H.slot l) = b ∧ r.time (P.edges.recv (H.slot l)) + 1 =
        r.time (P.edges.send (if b then N.advance (H.slot l) else H.slot l)) := by
      have he := hb l
      rw [← H.sinkAt, ← H.sourceAt] at he
      cases b
      · change r.time (P.edges.recv (H.slot l)) + 1 = r.time (P.edges.send (H.slot l)) at he
        exact ⟨by simp [on, he], he⟩
      · change r.time (P.edges.recv (H.slot l)) + 1 =
          r.time (P.edges.send (H.slot (finRotate _ l))) at he
        rw [H.next] at he
        have hn := fun e => N.advance_ne (H.slot l) (P.edges.injective (r.inj (he.symm.trans e)))
        exact ⟨decide_eq_true hn, he⟩
    rw [← H.next, (mode k).1, (mode (finRotate _ k)).1, H.next]
    exact ⟨rfl, (mode k).2⟩
  obtain ⟨v, hv, s, hs⟩ := N.read_settings on (fun j => (localStep j).1)
  let t := N.aux s * N.main hv
  refine ⟨v, hv, N.exact_of_oneOrbit (s := s) hv ((P.contract t).mp ?_)⟩
  apply r.oneOrbit _ P.start P.first
  · intro x hx
    by_cases hfix : P.Fixed x
    · rw [P.fixed t hfix]
      exact h x hfix (fun e => hx (e ▸ P.last))
    unfold Fixed at hfix
    push Not at hfix
    obtain ⟨j, rfl⟩ := hfix
    rw [P.paired, show t j = _ from hs j]
    exact (localStep j).2
  intro x hx
  have eq := r.inj (Nat.succ.inj ((r.finish hx).trans (r.finish P.last).symm))
  rw [eq, P.fixed t (fun j => (P.outside j).2.2.1), P.close]

/-- With the fixed steps and their clues verified independently of the
settings, an exact-one assignment gives a solution. -/
theorem complete [Finite A] [Finite B]
    (step : ∀ x, P.Fixed x → x ≠ P.finish → ∃ d, MovesInDirection x (P.base x) d)
    (good : ∀ (g : Cell i → Cell i), Function.Injective g → (∀ x, P.Fixed x → g x = P.base x) →
      ∀ x, P.Fixed x → (∀ j, x ≠ P.edges.send j) → (entry i x).2 ≠ 0 → Explains g x)
    {v} (hv : N.Consistent v) (he : N.Exact v) : OrientalHouseFeasible i := by
  obtain ⟨s, hs⟩ := (N.solvable_iff hv).mpr he
  let t := N.aux s * N.main hv
  let g := P.wire t
  have ho : OneOrbit g := (P.contract t).mpr hs
  have close : g P.finish = P.start := (P.fixed t (fun j => (P.outside j).2.2.1)).trans P.close
  have sur : Function.Surjective g :=
    ho (fun y => ∃ x, g x = y) (fun x _ => ⟨x, rfl⟩) P.start ⟨_, close⟩
  have hi := Finite.injective_iff_surjective.mpr sur
  have coordInj : Function.Injective (@coords i) := fun _ _ h =>
    Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  let ok (x : Cell i) := (entry i x).2 ≠ 0 → Explains g x
  have dom (j) : (∃ d, MovesInDirection (P.edges.recv j) (g (P.edges.recv j)) d) ∧
      ok (P.edges.recv j) ∧ ok (P.edges.send (t j)) := by
    obtain ⟨H, k, rfl⟩ := P.charts j
    obtain ⟨b, hb⟩ : ∃ b, t (H.slot k) = H.slot (setting _ b k) := by
      rcases N.dest hv s (H.slot k) with e | e
      · exact ⟨false, e⟩
      · exact ⟨true, e.trans (H.next k).symm⟩
    let l := setting _ b k
    have e : g (H.hub.recv k) = H.hub.send l := by
      rw [← H.sinkAt, ← H.sourceAt, show g = P.wire t from rfl, P.paired t, hb]
    rw [hb, H.sinkAt, H.sourceAt, e]
    obtain ⟨m, hl, c₁, c₂⟩ := Switch.valid H.hub b k
    have n₁ : coords (H.hub.recv k) ≠ i.1 := by
      rw [← H.sinkAt]; exact fun eq => (P.outside _).1 (coordInj (P.first.trans eq.symm))
    have n₂ : coords (H.hub.send l) ≠ i.1 := by
      rw [← H.sourceAt]; exact fun eq => (P.outside _).2.1 (coordInj (P.first.trans eq.symm))
    have n₃ : coords (H.hub.send l) ≠ i.2.1 := by
      rw [← H.sourceAt]; exact fun eq => (P.outside _).2.2.2 (coordInj (P.last.trans eq.symm))
    have fin : P.Fixed (P.base.symm (H.hub.recv k)) := by
      intro a ha
      apply P.edges.disjoint (H.slot k) a
      rw [H.sinkAt, ← P.base.apply_symm_apply (H.hub.recv k), ha]
      exact P.edges.pair a
    have fout : P.Fixed (H.hub.send l) := by
      rw [← H.sourceAt]; exact fun j => (P.edges.disjoint j _).symm
    have ha := entered hi n₁ ((P.fixed t fin).trans (P.base.apply_symm_apply _))
      (H.entryAt k).1 (H.entryAt k).2
    have hz := exited n₃ (P.fixed t fout) (H.exitAt l).1 (H.exitAt l).2
    exact ⟨m, c₁.explains ha (hz.prev (H.hub.internal k) e hl),
      c₂.explains (ha.next hi n₂ e hl) hz⟩
  apply ho.feasible P.start P.finish P.first P.last close
  · intro x hx
    by_cases hn : P.Fixed x
    · rw [show g x = P.base x from P.fixed t hn]
      exact step x hn hx
    unfold Fixed at hn
    push Not at hn
    obtain ⟨j, rfl⟩ := hn
    exact (dom j).1
  intro x
  by_cases hn : P.Fixed x
  · by_cases hsend : ∃ j, x = P.edges.send j
    · obtain ⟨j, rfl⟩ := hsend
      obtain ⟨k, rfl⟩ := t.surjective j
      exact (dom k).2.2
    exact good g hi (fun _ => P.fixed t) x hn (fun j e => hsend ⟨j, e⟩)
  unfold Fixed at hn
  push Not at hn
  obtain ⟨j, rfl⟩ := hn
  exact (dom j).2.1

end Ports

end Net

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
