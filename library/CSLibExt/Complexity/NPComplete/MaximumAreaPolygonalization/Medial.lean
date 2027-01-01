/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Contract
public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Switch
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Opening a wire in a system of switches

Each contact has two distinct vertices on its switch. From the first
vertex a compulsory wire leads to the second vertex of the next contact
at the disk. At least one intermediate vertex forces each wire. The
two available edges from a second vertex on its switch lead to the
first vertex of its own contact or of the next one. Remove the edge
immediately after a specified intermediate vertex and start a path at
the far end of the removed edge.

Closing the path gives two different neighbors at each vertex. The wires
force all but one neighbor at every switch vertex. The remaining edges
form a matching, so the decision to advance is constant around a switch.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Medial

open Equiv Equiv.Perm Switch

variable {V X : Type}

private theorem closePath {r : V → V → Prop} {a : V} (h : Spans r a) :
    ∃ p : Perm V, (∀ x y, p.SameCycle x y) ∧ ∀ x, p x ≠ a → r x (p x) := by
  classical
  obtain ⟨l, hn, hm, hc⟩ := h
  refine ⟨(a :: l).formPerm, fun x y => hn.isCycleOn_formPerm.2 (hm x) (hm y), ?_⟩
  intro x
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hm x)
  by_cases he : i = l.length
  · subst i
    simp
  have hi' : i + 1 < (a :: l).length := by simp only [List.length_cons] at *; omega
  rw [List.formPerm_apply_lt_getElem _ hn _ hi']
  exact fun _ => List.isChain_iff_getElem.mp hc _ hi'

private theorem openPath [Finite V] {r : V → V → Prop} {a : V} (p : Perm V)
    (hp : ∀ x y, p.SameCycle x y) (hr : ∀ x, p x ≠ a → r x (p x)) : Spans r a := by
  classical
  let := Fintype.ofFinite V
  by_cases ha : p a = a
  · exact ⟨[], by simp, fun x => by simp [(hp a x).eq_of_left ha], List.isChain_singleton _⟩
  have hm := mem_support.mpr ha
  have hh : ∀ x, x ∈ p.toList a := fun x => mem_toList_iff.mpr ⟨hp _ _, hm⟩
  have hn := nodup_toList p a
  have hz := toList_getElem_zero p a hm
  have hc : (p.toList a).IsChain r := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have he : (p.toList a)[i + 1] = p (p.toList a)[i] := by
      rw [getElem_toList, getElem_toList, pow_succ', mul_apply]
    rw [he]
    apply hr
    rw [← he]
    intro h
    exact Nat.succ_ne_zero i (hn.getElem_inj_iff.mp (h.trans hz.symm))
  cases he : p.toList a with
  | nil => exact absurd (hh a) (by simp [he])
  | cons b l =>
    have : b = a := by simpa [he] using hz
    subst b
    rw [he] at hn hh hc
    exact ⟨l, hn, hh, hc⟩

/-- A collection of disjoint directed wires from `first i` to
`second (τ i)`. The label `dst` is fixed along a wire and identifies
its destination. The rank decreases strictly at each step. Each wire
has at least one intermediate vertex, and `cut` is such a vertex.
The value of `next` on second vertices plays no role. -/
structure Wiring (V : Type) (τ : Perm X) where
  first : X → V
  second : X → V
  dst : V → X
  next : V → V
  rank : V → ℕ
  cut : V
  start : ∀ i, dst (first i) = τ i
  finish : ∀ i, dst (second i) = i
  disjoint : ∀ i j, first i ≠ second j
  step : ∀ x, x ∉ Set.range second → dst (next x) = dst x
  decrease : ∀ x, x ∉ Set.range second → rank (next x) < rank x
  internal : ∀ x, x ∉ Set.range second → next x ∉ Set.range first
  pred : ∀ x, x ∉ Set.range first → ∃! y, y ∉ Set.range second ∧ next y = x
  bend : ∀ i, next (first i) ∉ Set.range second
  cutStart : cut ∉ Set.range first
  cutEnd : cut ∉ Set.range second

namespace Wiring

variable {τ : Perm X} (w : Wiring V τ) (σ : Perm X)

/-- A directed wire edge or a step at a switch with successor `σ`. -/
def Edge (x y : V) : Prop :=
  (x ∉ Set.range w.second ∧ w.next x = y) ∨
    ∃ i, x = w.second i ∧ (y = w.first i ∨ y = w.first (σ i))

/-- Both orientations of all edges except the directed wire step
from `cut` and its reversal. -/
def Adj (x y : V) : Prop :=
  (x ≠ w.cut ∧ w.Edge σ x y) ∨ (y ≠ w.cut ∧ w.Edge σ y x)

variable {w σ} {x y z : V} {p : Perm V}

private theorem first_ne (w : Wiring V τ) (i : X) : w.first i ∉ Set.range w.second :=
  fun ⟨j, h⟩ => w.disjoint i j h.symm

private theorem second_ne (w : Wiring V τ) (i : X) : w.second i ∉ Set.range w.first :=
  fun ⟨j, h⟩ => w.disjoint j i h

private theorem second_inj (w : Wiring V τ) : Function.Injective w.second :=
  Function.LeftInverse.injective w.finish

private theorem first_inj (w : Wiring V τ) : Function.Injective w.first := by
  intro i j h
  exact τ.injective (by rw [← w.start, ← w.start, h])

private theorem next_inj (hx : x ∉ Set.range w.second) (hy : y ∉ Set.range w.second)
    (h : w.next x = w.next y) : x = y :=
  (w.pred _ (w.internal _ hy)).unique ⟨hx, h⟩ ⟨hy, rfl⟩

private theorem to_end (c : V → Prop)
    (hc : ∀ x, x ∉ Set.range w.second → c (w.next x) = c x) (x : V) :
    c (w.second (w.dst x)) = c x := by
  by_cases h : x ∈ Set.range w.second
  · obtain ⟨i, rfl⟩ := h
    rw [w.finish]
  · have h' := to_end c hc (w.next x)
    rw [w.step _ h, hc _ h] at h'
    exact h'
termination_by w.rank x
decreasing_by exact w.decrease _ h

/-- On a finite wiring, a matching choosing one of the two allowed successors
at each contact and giving one cycle after disk rotation induces a
spanning path starting immediately after the cut. -/
theorem complete [Finite V] (w : Wiring V τ) (k : Perm X)
    (hk : ∀ i, k i = i ∨ k i = σ i) (hone : ∀ i j, (τ * k).SameCycle i j) :
    Spans (w.Adj σ) (w.next w.cut) := by
  classical
  let f (x : V) := if x ∈ Set.range w.second then w.first (k (w.dst x)) else w.next x
  have hinj : Function.Injective f := by
    intro x y h
    by_cases hx : x ∈ Set.range w.second <;> by_cases hy : y ∈ Set.range w.second <;>
      simp only [f, hx, hy, ↓reduceIte] at h
    · obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := hy
      rw [w.finish, w.finish] at h
      rw [k.injective (w.first_inj h)]
    · exact False.elim (w.internal _ hy ⟨_, h⟩)
    · exact False.elim (w.internal _ hx ⟨_, h.symm⟩)
    · exact next_inj hx hy h
  let p : Perm V := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  have hp (x : V) (hx : x ∉ Set.range w.second) : p x = w.next x := by
    change f x = _
    simp only [f, hx, ↓reduceIte]
  have hs (i : X) : p (w.second i) = w.first (k i) := by
    change f _ = _
    simp [f, w.finish]
  apply openPath p
  · intro a b
    let c := p.SameCycle a
    have hc (x : V) (hx : x ∉ Set.range w.second) : c (w.next x) = c x := by
      rw [← hp _ hx]
      exact propext sameCycle_apply_right
    have hi (i : X) : c (w.second i) = c (w.second ((τ * k) i)) := by
      rw [Perm.mul_apply, ← w.start, to_end c hc, ← hs]
      exact propext sameCycle_apply_right.symm
    have eq : c (w.second (w.dst a)) = c (w.second (w.dst b)) :=
      (sameCycle_setoid_le_iff (s := Setoid.ker (c ∘ w.second))).mpr hi (hone _ _)
    rw [to_end c hc, to_end c hc] at eq
    exact eq.mp (.refl _ _)
  · intro x hx
    refine .inl ⟨fun h => hx (h ▸ hp w.cut w.cutEnd), ?_⟩
    by_cases h : x ∈ Set.range w.second
    · obtain ⟨i, rfl⟩ := h
      exact .inr ⟨i, rfl, by rw [hs]; exact (hk i).imp (congrArg _) (congrArg _)⟩
    · exact .inl ⟨h, (hp _ h).symm⟩

private def Used (p : Perm V) (x y : V) : Prop := p x = y ∨ p y = x

private theorem Used.symm (h : Used p x y) : Used p y x := Or.symm h

private theorem Used.other {v : V} (hx : Used p x y) (hy : Used p x z) (hv : Used p x v)
    (hz : z ≠ y) (hne : v ≠ y) : z = v := by
  have inj := p.injective
  unfold Used at *
  grind

private theorem different [Finite V] (w : Wiring V τ) (hp : ∀ x y, p.SameCycle x y)
    (x : V) : p x ≠ p.symm x := by
  intro h
  have h2 : p (p x) = x := by rw [h, apply_symm_apply]
  have cover (y : V) : y = x ∨ y = p x := by
    obtain ⟨n, rfl⟩ := (hp x y).exists_nat_pow_eq
    induction n with
    | zero => exact .inl rfl
    | succ n ih =>
      rw [pow_succ', mul_apply]
      rcases ih with ih | ih
      · exact .inr (congrArg p ih)
      · exact .inl ((congrArg p ih).trans h2)
  let i := w.dst w.cut
  have h₁ : w.first i ≠ w.cut := fun h => w.cutStart ⟨i, h⟩
  have h₂ : w.second i ≠ w.cut := fun h => w.cutEnd ⟨i, h⟩
  have h₃ := w.disjoint i i
  have := cover (w.first i)
  have := cover (w.second i)
  have := cover w.cut
  grind

private theorem restore [Finite V] (hp : ∀ x y, p.SameCycle x y)
    (ha : ∀ x, p x ≠ w.next w.cut → w.Adj σ x (p x)) :
    ∀ x, w.Edge σ x (p x) ∨ w.Edge σ (p x) x := by
  have pred (x : V) (h : w.Adj σ w.cut x) : x ∉ Set.range w.second ∧ w.next x = w.cut := by
    rcases h with h | ⟨_, h | ⟨i, _, h | h⟩⟩
    · exact False.elim (h.1 rfl)
    · exact h
    · exact False.elim (w.cutStart ⟨_, h.symm⟩)
    · exact False.elim (w.cutStart ⟨_, h.symm⟩)
  have hclose : p w.cut = w.next w.cut := by
    by_contra h
    have h₁ := pred _ (ha _ h)
    have h₂ : p (p.symm w.cut) ≠ w.next w.cut := by
      rw [apply_symm_apply]
      exact fun he => (lt_irrefl _ : ¬w.rank w.cut < w.rank w.cut)
        ((congrArg w.rank he).symm ▸ w.decrease _ w.cutEnd)
    have he := ha _ h₂
    rw [apply_symm_apply] at he
    have h₃ := pred _ he.symm
    exact different w hp _ (next_inj h₁.1 h₃.1 (h₁.2.trans h₃.2.symm))
  intro x
  by_cases h : p x = w.next w.cut
  · have he := p.injective (h.trans hclose.symm)
    subst x
    exact .inl (.inl ⟨w.cutEnd, hclose.symm⟩)
  exact (ha _ h).imp And.right And.right

private theorem another [Finite V] (w : Wiring V τ) (hp : ∀ x y, p.SameCycle x y)
    (x z : V) : ∃ y, Used p x y ∧ y ≠ z := by
  by_cases h : p x = z
  · exact ⟨p.symm x, .inr (apply_symm_apply _ _), h ▸ (different w hp x).symm⟩
  · exact ⟨_, .inl rfl, h⟩

private theorem Used.edge (h : Used p x y) (he : ∀ v, w.Edge σ v (p v) ∨ w.Edge σ (p v) v) :
    w.Edge σ x y ∨ w.Edge σ y x := by
  rcases h with rfl | rfl
  · exact he x
  · exact (he y).symm

private theorem forced [Finite V] (hp : ∀ x y, p.SameCycle x y)
    (he : ∀ v, w.Edge σ v (p v) ∨ w.Edge σ (p v) v)
    (hx : x ∉ Set.range w.second) : Used p x (w.next x) := by
  have mid (a b : V) (ha : a ∉ Set.range w.second) (hb : b ∉ Set.range w.first)
      (hc : b ∉ Set.range w.second) (hab : w.next a = b) (z : V) (h : Used p b z) :
      z = w.next b ∨ z = a := by
    rcases h.edge he with (h | ⟨i, eq, _⟩) | (h | ⟨i, _, eq | eq⟩)
    · exact .inl h.2.symm
    · exact False.elim (hc ⟨_, eq.symm⟩)
    · exact .inr (next_inj h.1 ha (h.2.trans hab.symm))
    · exact False.elim (hb ⟨_, eq.symm⟩)
    · exact False.elim (hb ⟨_, eq.symm⟩)
  by_cases hf : x ∈ Set.range w.first
  · obtain ⟨i, rfl⟩ := hf
    obtain ⟨y, hy, hne⟩ := another w hp (w.next (w.first i)) (w.next (w.next (w.first i)))
    have eq := (mid _ _ hx (w.internal _ hx) (w.bend i) rfl _ hy).resolve_left hne
    exact eq ▸ hy.symm
  obtain ⟨z, ⟨hz, hz'⟩, _⟩ := w.pred x hf
  obtain ⟨y, hy, hne⟩ := another w hp x z
  exact (mid _ _ hz hf hx hz' _ hy |>.resolve_right hne) ▸ hy

private theorem matching [Finite V] (hp : ∀ x y, p.SameCycle x y)
    (he : ∀ v, w.Edge σ v (p v) ∨ w.Edge σ (p v) v) (i : X) :
    ∃ j, (j = i ∨ j = σ i) ∧ Used p (w.second i) (w.first j) ∧
      ∀ k, Used p (w.second i) (w.first k) → k = j := by
  obtain ⟨z, ⟨hz, hz'⟩, _⟩ := w.pred _ (w.second_ne i)
  have hm : z ∉ Set.range w.first := by
    rintro ⟨k, rfl⟩
    exact w.bend k ⟨_, hz'.symm⟩
  have hprev := (forced hp he hz).symm
  rw [hz'] at hprev
  obtain ⟨y, hy, hne⟩ := another w hp (w.second i) z
  have choose : ∃ j, (j = i ∨ j = σ i) ∧ y = w.first j := by
    rcases hy.edge he with (h | ⟨k, eq, hk⟩) | (h | ⟨k, _, eq | eq⟩)
    · exact False.elim (h.1 ⟨i, rfl⟩)
    · obtain rfl := w.second_inj eq
      exact hk.elim (fun h => ⟨_, .inl rfl, h⟩) (fun h => ⟨_, .inr rfl, h⟩)
    · exact False.elim (hne (next_inj h.1 hz (h.2.trans hz'.symm)))
    · exact False.elim (w.second_ne _ ⟨_, eq.symm⟩)
    · exact False.elim (w.second_ne _ ⟨_, eq.symm⟩)
  obtain ⟨j, hj, rfl⟩ := choose
  exact ⟨j, hj, hy, fun k hk =>
    w.first_inj (hprev.other hk hy (fun eq => hm ⟨_, eq⟩) hne)⟩

private theorem match_inj [Finite V] (hp : ∀ x y, p.SameCycle x y)
    (he : ∀ v, w.Edge σ v (p v) ∨ w.Edge σ (p v) v)
    (k : X → X) (hm : ∀ i, Used p (w.second i) (w.first (k i))) :
    Function.Injective k := by
  intro i j h
  have hfix := forced hp he (w.first_ne (k j))
  have hne (l : X) : w.second l ≠ w.next (w.first (k j)) := fun e => w.bend _ ⟨_, e⟩
  have hi := (hm i).symm
  rw [h] at hi
  exact w.second_inj (hfix.other hi (hm j).symm (hne i) (hne j))

/-- On a finite wiring a spanning path after the cut determines a matching and a
single cycle of the matching followed by disk rotation. -/
theorem sound [Finite V] (h : Spans (w.Adj σ) (w.next w.cut)) :
    ∃ k : Perm X, (∀ i, k i = i ∨ k i = σ i) ∧ ∀ i j, (τ * k).SameCycle i j := by
  classical
  obtain ⟨p, hp, ha⟩ := closePath h
  have he := restore hp ha
  choose f hf hm hu using matching hp he
  have := Finite.of_injective _ w.first_inj
  let k : Perm X := ofBijective f (Finite.injective_iff_bijective.mp (match_inj hp he f hm))
  refine ⟨k, hf, ?_⟩
  have hstep (x y : V) (h : Used p x y) (hxy : w.Edge σ x y) :
      (τ * k).SameCycle (w.dst x) (w.dst y) := by
    rcases hxy with ⟨hx, rfl⟩ | ⟨i, rfl, (rfl | rfl)⟩
    · rw [w.step _ hx]
    all_goals
      rw [w.finish, w.start]
      have : (τ * k).SameCycle i (τ (f i)) :=
        sameCycle_apply_right.mpr (SameCycle.refl (τ * k) i)
      simpa only [← hu i _ h] using this
  let s := Setoid.comap w.dst (SameCycle.setoid (τ * k))
  have hs : SameCycle.setoid p ≤ s := by
    apply sameCycle_setoid_le_iff.mpr
    intro x
    exact (he x).elim (hstep _ _ (.inl rfl)) (fun h => (hstep _ _ (.inr rfl) h).symm)
  intro i j
  have h' : (τ * k).SameCycle (w.dst (w.second i)) (w.dst (w.second j)) :=
    hs (hp _ _)
  rwa [w.finish, w.finish] at h'

private theorem pieces (k σ : Perm X) (hk : ∀ i, k i = i ∨ k i = σ i) :
    ∃ v : X → Bool, (∀ i, v (σ i) = v i) ∧ ∀ i, k i = if v i then σ i else i := by
  classical
  have eq (i : X) : k (σ i) = σ i ↔ k i = i := by
    constructor
    · intro h
      rcases hk i with hi | hi
      · exact hi
      · exact hi.trans (k.injective (hi.trans h.symm)).symm
    · intro h
      obtain ⟨j, hj⟩ := k.surjective (σ i)
      rcases hk j with he | he
      · rwa [← hj, he]
      · obtain rfl := σ.injective (he.symm.trans hj)
        rwa [← hj, h]
  refine ⟨fun i => decide (k i ≠ i), fun i => by simp only [ne_eq, eq i], ?_⟩
  intro i
  by_cases h : k i = i
  · simp [h]
  · simp only [h, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    exact (hk i).resolve_left h

end Wiring

open Kind Diagram

variable {E : Type} (g : Diagram E)

/-- Rotation of all switch contacts, including both contacts of each
optional join, in the absence of any passes. -/
def advance : Perm (Contact E) :=
  switches (g := g) (u := fun _ => true) (fun _ => rfl) (fun _ => true)

private theorem realize {k : Perm (Contact E)}
    (hk : ∀ i, k i = i ∨ k i = advance g i) :
    ∃ (u : E → Bool) (hu : g.Uniform u) (o : E → Bool), k = switches hu o := by
  obtain ⟨v, hv, hd⟩ := Wiring.pieces k _ hk
  have hm (e : E) : v (leaf, e) = v (main, e) := hv (main, e)
  have hl (e : E) : v (main, g.s e) = v (leaf, e) := hv (leaf, e)
  have hi (e : E) : v (incoming, e) = v (outgoing, g.face.symm e) := (hv (incoming, e)).symm
  refine ⟨fun e => v (main, e), fun e => (hl e).trans (hm e), fun e => v (outgoing, e), ?_⟩
  apply Perm.ext
  rintro ⟨b, e⟩
  rw [hd]
  cases b <;> simp [advance, switches, route, hm, hi]

private theorem allowed {u : E → Bool} (hu : g.Uniform u) (o : E → Bool) (i : Contact E) :
    switches hu o i = i ∨ switches hu o i = advance g i := by
  obtain ⟨b, e⟩ := i
  cases b <;> simp [switches, route, advance]

/-- For a finite regular diagram and a wiring with a finite vertex type, there exists a
spanning path in the open wiring starting at `w.next w.cut` if and only if there exist
uniform decisions serving all disks and avoiding double turns at binary disks. -/
theorem spans_iff [Finite V] [Finite E] (w : Wiring V g.disk) (hr : g.Regular) :
    Spans (w.Adj (advance g)) (w.next w.cut) ↔ ∃ u, g.Uniform u ∧ g.Valid u := by
  constructor
  · intro h
    obtain ⟨k, hk, hc⟩ := Wiring.sound h
    obtain ⟨u, hu, o, rfl⟩ := realize g hk
    exact ⟨u, hu, Diagram.sound hr (hu := hu) (o := o) hc⟩
  · rintro ⟨u, hu, hv⟩
    obtain ⟨o, ho⟩ := (single_iff hr hu).mpr hv
    exact w.complete _ (allowed g hu o) ho

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Medial
