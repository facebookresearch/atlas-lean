/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.NurikabeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith

/-!
# NURIKABE belongs to NP

Give each cell a component number (zero for black), a depth, a slot and a component size.
A neighbour of smaller depth witnesses a step towards the unique root of a number. Adjacent
cells of the same colour agree on the number. The slots give a bijection of each component
with an initial segment: the verifier checks uniqueness and the absence of gaps locally.
Thus even the size test needs only comparisons and successor tests on binary naturals.

The certificate lists cell records in arbitrary order. Closure under stepping right and down
from the origin ensures coverage. All searches are over that list, not over a range given by
a binary label.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Nurikabe

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory SimpleGraph
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit
open Cslib.Complexity.PolynomialEncoding.Decoded

private structure Mark where
  tag : ℕ
  depth : ℕ
  slot : ℕ
  total : ℕ

private def Mark.Small (a : Mark) (n : ℕ) : Prop :=
  a.tag ≤ n ∧ a.depth ≤ n ∧ a.slot ≤ n ∧ a.total ≤ n

private def Mark.Clue (a : Mark) (k : ℕ) : Prop :=
  ((a.tag = 0 ∨ a.depth ≠ 0) → k = 0) ∧ (a.tag ≠ 0 → a.depth = 0 → k = a.total)

private def Mark.Same (a d : Mark) (eq : Prop) : Prop :=
  a.tag = d.tag → a.total = d.total ∧ (a.slot = d.slot → eq) ∧
    (a.depth = 0 → d.depth = 0 → eq)

private abbrev Cell (i : NurikabeInstance) := Fin (rows i) × Fin (cols i)
private abbrev Filling := ℕ → ℕ → Bool
private abbrev Area (i : NurikabeInstance) (p : Filling) (b : Bool) :=
  (Grid i).induce {x | p x.1 x.2 = b}

/-! ### The meaning of the marks on a single colour -/

section Components

variable {V : Type} {G : SimpleGraph V} {m : V → Mark}

private structure Valid (G : SimpleGraph V) (m : V → Mark) : Prop where
  edge : ∀ x y, G.Adj x y → (m x).tag = (m y).tag
  same : ∀ x y, (m x).Same (m y) (x = y)
  parent : ∀ x, (m x).depth = 0 ∨ ∃ y, G.Adj x y ∧ (m y).depth < (m x).depth
  bound : ∀ x, (m x).slot < (m x).total
  prev : ∀ x, (m x).slot = 0 ∨ ∃ y, (m x).tag = (m y).tag ∧ (m y).slot + 1 = (m x).slot
  next : ∀ x, (m x).slot + 1 = (m x).total ∨
    ∃ y, (m x).tag = (m y).tag ∧ (m x).slot + 1 = (m y).slot

private theorem Valid.constant (h : Valid G m) {x y : V} (r : G.Reachable x y) :
    (m x).tag = (m y).tag := by
  obtain ⟨w⟩ := r
  induction w with
  | nil => rfl
  | cons a _ ih => exact (h.edge _ _ a).trans ih

private theorem Valid.root (h : Valid G m) (x : V) :
    ∃ y, G.Reachable x y ∧ (m y).depth = 0 := by
  induction x using WellFounded.induction (measure (fun v => (m v).depth)).wf with
  | h x ih =>
    rcases h.parent x with e | ⟨y, a, d⟩
    · exact ⟨x, .rfl, e⟩
    obtain ⟨z, hz, hd⟩ := ih y d
    exact ⟨z, a.reachable.trans hz, hd⟩

private theorem Valid.reach (h : Valid G m) {x y : V} (e : (m x).tag = (m y).tag) :
    G.Reachable x y := by
  obtain ⟨u, hu, du⟩ := h.root x
  obtain ⟨v, hv, dv⟩ := h.root y
  have t := (h.constant hu).symm.trans (e.trans (h.constant hv))
  have eq := (h.same u v t).2.2 du dv
  exact hu.trans (eq ▸ hv.symm : G.Reachable u y)

private theorem Valid.count (h : Valid G m) (C : G.ConnectedComponent) {x : V} (hx : x ∈ C.supp) :
    C.supp.ncard = (m x).total := by
  have tag (v : C) := h.constant (C.reachable_of_mem_supp hx v.property)
  have size (v : C) := (h.same _ _ (tag v)).1
  let f : C → Fin (m x).total := fun v => ⟨(m v).slot, (size v).symm ▸ h.bound v⟩
  have inj : Function.Injective f := fun a b hab =>
    Subtype.ext ((h.same _ _ ((tag a).symm.trans (tag b))).2.1 (congrArg Fin.val hab))
  have supply : ∀ k < (m x).total, ∃ v : C, (m v).slot = k := by
    intro k hk
    induction k with
    | zero =>
      suffices ∀ w : C, ∃ v : C, (m v).slot = 0 from this ⟨x, hx⟩
      intro w
      induction w using WellFounded.induction (measure (fun u : C => (m u).slot)).wf with
      | h w ih =>
        rcases h.prev w with z | ⟨y, t, s⟩
        · exact ⟨w, z⟩
        have hy : y ∈ C.supp := (ConnectedComponent.sound (h.reach t)).symm.trans w.property
        exact ih ⟨y, hy⟩ (show (m y).slot < (m w).slot by omega)
    | succ k ih =>
      obtain ⟨w, hw⟩ := ih (by omega)
      rcases h.next w with z | ⟨y, t, s⟩
      · have := size w
        omega
      have hy : y ∈ C.supp := (ConnectedComponent.sound (h.reach t)).symm.trans w.property
      exact ⟨⟨y, hy⟩, s.symm.trans (congrArg Nat.succ hw)⟩
  have surj : Function.Surjective f := by
    intro k
    obtain ⟨v, hv⟩ := supply k k.isLt
    exact ⟨v, Fin.ext hv⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inj, surj⟩)).trans (Nat.card_fin _)

-- In the other direction, number the vertices of each component independently of their
-- distances. The component number may be chosen freely subject to injectivity.
private theorem makeMarks [Finite V] (G : SimpleGraph V) (t : G.ConnectedComponent → ℕ)
    (inj : Function.Injective t) (small : ∀ C, t C ≤ Nat.card V)
    (r : ∀ C : G.ConnectedComponent, C) :
    ∃ m : V → Mark, Valid G m ∧ (∀ x, (m x).Small (Nat.card V)) ∧
      ∀ (C : G.ConnectedComponent) (x : C),
        (m x).tag = t C ∧ ((m x).depth = 0 ↔ r C = x) ∧ (m x).total = Nat.card C := by
  classical
  let a (C : G.ConnectedComponent) (x : C) : Mark :=
    ⟨t C, C.toSimpleGraph.dist (r C) x, Finite.equivFin C x, Nat.card C⟩
  let m (x : V) := a (G.connectedComponentMk x) ⟨x, rfl⟩
  have onC (C : G.ConnectedComponent) (x : C) : m x = a C x := by
    obtain ⟨v, hv⟩ := x
    change G.connectedComponentMk v = C at hv
    subst C
    rfl
  have tag (x : V) : (m x).tag = t (G.connectedComponentMk x) := rfl
  refine ⟨m, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact fun _ _ adj => congrArg t (ConnectedComponent.sound adj.reachable)
  · intro x y e
    let C := G.connectedComponentMk x
    let u : C := ⟨x, rfl⟩
    let v : C := ⟨y, (inj e).symm⟩
    change (m u).total = (m v).total ∧ _
    rw [onC C u, onC C v]
    refine ⟨rfl, ?_, ?_⟩
    · intro he
      exact congrArg Subtype.val ((Finite.equivFin C).injective (Fin.ext he) : u = v)
    · intro du dv
      have eu : r C = u := C.connected_toSimpleGraph.dist_eq_zero_iff.mp du
      have ev : r C = v := C.connected_toSimpleGraph.dist_eq_zero_iff.mp dv
      exact congrArg Subtype.val (eu.symm.trans ev)
  · intro x
    let C := G.connectedComponentMk x
    let u : C := ⟨x, rfl⟩
    by_cases h : u = r C
    · exact Or.inl (C.connected_toSimpleGraph.dist_eq_zero_iff.mpr h.symm)
    obtain ⟨v, hv, d⟩ := SimpleGraph.exists_parent C.connected_toSimpleGraph h
    refine Or.inr ⟨v, hv, ?_⟩
    rw [onC C v]
    exact Nat.lt_of_succ_le d.le
  · exact fun x => (Finite.equivFin (G.connectedComponentMk x) ⟨x, rfl⟩).isLt
  · intro x
    by_cases z : (m x).slot = 0
    · exact Or.inl z
    let C := G.connectedComponentMk x
    have lt : (m x).slot < Nat.card C := (Finite.equivFin C ⟨x, rfl⟩).isLt
    obtain ⟨v, hv⟩ := (Finite.equivFin C).surjective ⟨(m x).slot - 1, by omega⟩
    refine Or.inr ⟨v, ?_⟩
    rw [onC C v]
    exact ⟨rfl, (congrArg Nat.succ (congrArg Fin.val hv)).trans
      (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr z))⟩
  · intro x
    let C := G.connectedComponentMk x
    have lt : (m x).slot < Nat.card C := (Finite.equivFin C ⟨x, rfl⟩).isLt
    rcases (Nat.succ_le_of_lt lt).eq_or_lt with z | l
    · exact Or.inl z
    obtain ⟨v, hv⟩ := (Finite.equivFin C).surjective ⟨(m x).slot + 1, l⟩
    refine Or.inr ⟨v, ?_⟩
    rw [onC C v]
    exact ⟨rfl, (congrArg Fin.val hv).symm⟩
  · intro x
    let C := G.connectedComponentMk x
    let u : C := ⟨x, rfl⟩
    let _ := Fintype.ofFinite C
    have le : Nat.card C ≤ Nat.card V := Nat.card_le_card_of_injective _ Subtype.val_injective
    obtain ⟨p, hp, hd⟩ := (C.connected_toSimpleGraph.preconnected (r C) u).exists_path_of_dist
    have hl := hp.length_lt
    rw [hd, ← Nat.card_eq_fintype_card] at hl
    exact ⟨small C, hl.le.trans le, (Finite.equivFin C u).isLt.le.trans le, le⟩
  · intro C x
    rw [onC]
    exact ⟨rfl, C.connected_toSimpleGraph.dist_eq_zero_iff, rfl⟩

end Components

private abbrev Painted (i : NurikabeInstance) (p : Filling) (b : Bool) :=
  {x : Cell i // p x.1 x.2 = b}

private structure Marked (i : NurikabeInstance) (p : Filling) (m : Cell i → Mark) : Prop where
  colour : ∀ x, (m x).tag = 0 ↔ p x.1 x.2 = true
  clue : ∀ x, (m x).Clue (label i x)
  valid : ∀ b, Valid (Area i p b) (fun x => m x.val)
  square : ∀ r c, r + 1 < rows i → c + 1 < cols i →
    ¬ (p r c = true ∧ p r (c + 1) = true ∧ p (r + 1) c = true ∧ p (r + 1) (c + 1) = true)

variable {i : NurikabeInstance} {p : Filling}

private theorem Marked.solves {m : Cell i → Mark} (h : Marked i p m) : Solves i p := by
  have white (v : Painted i p false) : (m v.val).tag ≠ 0 := fun e =>
    Bool.false_ne_true (v.property.symm.trans ((h.colour _).mp e))
  refine ⟨fun x hx => Bool.eq_false_iff.mpr fun e =>
    hx ((h.clue x).1 (.inl ((h.colour x).mpr e))), ?_, ?_, h.square⟩
  · intro C
    have g := h.valid false
    obtain ⟨x, hx⟩ := C.nonempty_supp
    obtain ⟨y, r, d⟩ := g.root x
    have hy : y ∈ C.supp := (ConnectedComponent.sound r).symm.trans hx
    have sz := (h.clue y.val).2 (white y) d
    have pos : 0 < (m y.val).total := Nat.zero_lt_of_lt (g.bound y)
    refine ⟨y, hy, sz.symm ▸ pos.ne', ?_, (g.count C hy).trans sz.symm⟩
    intro w hw hwk
    have dw : (m w.val).depth = 0 := by_contra fun hn => hwk ((h.clue w.val).1 (.inr hn))
    exact (g.same w y (g.constant (C.reachable_of_mem_supp hw hy))).2.2 dw d
  · intro x y
    exact (h.valid true).reach (((h.colour x.val).mpr x.property).trans
      ((h.colour y.val).mpr y.property).symm)

private theorem paintMarks (h : Solves i p) (b : Bool) :
    ∃ m : Painted i p b → Mark, Valid (Area i p b) m ∧ ∀ v,
      ((m v).tag = 0 ↔ b = true) ∧ (m v).Clue (label i v.val) ∧
      (m v).Small (Nat.card (Cell i)) := by
  classical
  let V := Painted i p b
  let G := Area i p b
  let t (C : G.ConnectedComponent) :=
    if b then 0 else (Finite.equivFin G.ConnectedComponent C).val + 1
  have roots (C : G.ConnectedComponent) : ∃ r : C, ∀ x : C,
      (b = true ∨ r ≠ x → label i x.val.val = 0) ∧
      (b ≠ true → r = x → label i x.val.val = Nat.card C) := by
    cases b with
    | true =>
      obtain ⟨v, hv⟩ := C.nonempty_supp
      refine ⟨⟨v, hv⟩, fun x => ⟨fun _ => ?_, fun hn => (hn rfl).elim⟩⟩
      by_contra hk
      exact Bool.false_ne_true ((h.1 _ hk).symm.trans x.val.property)
    | false =>
      obtain ⟨v, hv, _, uniq, sz⟩ := h.2.1 C
      refine ⟨⟨v, hv⟩, fun x => ⟨?_, ?_⟩⟩
      · rintro (e | ne)
        · contradiction
        by_contra hk
        exact ne (Subtype.ext (uniq _ x.property hk).symm)
      · rintro _ rfl
        exact sz.symm
  choose r hr using roots
  have inj : Function.Injective t := by
    intro C D e
    cases b with
    | false => exact (Finite.equivFin _).injective (Fin.ext (Nat.succ.inj e))
    | true =>
      obtain ⟨x, hx⟩ := C.nonempty_supp
      obtain ⟨y, hy⟩ := D.nonempty_supp
      exact (C.mem_supp_iff x |>.mp hx).symm.trans
        ((ConnectedComponent.sound (h.2.2.1 x y)).trans hy)
  have small (C : G.ConnectedComponent) : t C ≤ Nat.card V := by
    have le := Nat.card_le_card_of_surjective G.connectedComponentMk
      (fun D => D.nonempty_supp)
    unfold t
    split
    · exact Nat.zero_le _
    · exact (Finite.equivFin G.ConnectedComponent C).isLt.trans_le le
  obtain ⟨m, valid, bound, spec⟩ := makeMarks G t inj small r
  refine ⟨m, valid, fun v => ?_⟩
  let C := G.connectedComponentMk v
  let x : C := ⟨v, rfl⟩
  obtain ⟨ht, hd, hs⟩ := spec C x
  have col : (m v).tag = 0 ↔ b = true := by
    change (m x).tag = 0 ↔ _
    rw [ht]
    simp [t]
  have le : Nat.card V ≤ Nat.card (Cell i) :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  obtain ⟨a, d, j, n⟩ := bound v
  refine ⟨col, ⟨?_, ?_⟩, a.trans le, d.trans le, j.trans le, n.trans le⟩
  · exact fun e => (hr C x).1 (e.imp col.mp (mt hd.mpr))
  · exact fun e z => ((hr C x).2 (mt col.mpr e) (hd.mp z)).trans hs.symm

private theorem marked_of_solves (h : Solves i p) :
    ∃ m, Marked i p m ∧ ∀ x, (m x).Small (Nat.card (Cell i)) := by
  choose f valid spec using paintMarks h
  let m (x : Cell i) := f (p x.1 x.2) ⟨x, rfl⟩
  refine ⟨m, ⟨fun x => (spec _ ⟨x, rfl⟩).1, fun x => (spec _ ⟨x, rfl⟩).2.1, ?_, h.2.2.2⟩,
    fun x => (spec _ ⟨x, rfl⟩).2.2⟩
  intro b
  have e : (fun x : Painted i p b => m x.val) = f b := by
    funext ⟨x, hx⟩
    subst b
    rfl
  exact e.symm ▸ valid b

/-! ### Local tests on records -/

private structure Entry where
  r : ℕ
  c : ℕ
  a : Mark

private def record (m : Cell i → Mark) (x : Cell i) : Entry := ⟨x.1, x.2, m x⟩

private def Entry.Near (e f : Entry) : Prop :=
  ((e.r + 1 = f.r ∨ f.r + 1 = e.r) ∧ e.c = f.c) ∨
    ((e.c + 1 = f.c ∨ f.c + 1 = e.c) ∧ e.r = f.r)

private theorem near_iff {m : Cell i → Mark} {x y : Cell i} :
    (record m x).Near (record m y) ↔ (Grid i).Adj x y := by
  simp only [Entry.Near, record, Grid, boxProd_adj, pathGraph_adj, Fin.ext_iff]

private def Entry.Pair (e f : Entry) : Prop :=
  (e.r = f.r → e.c = f.c → e.a = f.a) ∧
  (e.Near f → e.a.tag ≠ 0 → f.a.tag ≠ 0 → e.a.tag = f.a.tag) ∧
  e.a.Same f.a (e.r = f.r ∧ e.c = f.c)

private def BlackAt (E : Set Entry) (r c : ℕ) : Prop :=
  ∃ f ∈ E, f.a.tag = 0 ∧ r = f.r ∧ c = f.c

private def NoPool (E : Set Entry) (e : Entry) : Prop :=
  ¬ (e.a.tag = 0 ∧ BlackAt E e.r (e.c + 1) ∧ BlackAt E (e.r + 1) e.c ∧
    BlackAt E (e.r + 1) (e.c + 1))

private def Steps (E : Set Entry) (e : Entry) : Prop :=
  (e.a.depth = 0 ∨ ∃ f ∈ E, e.a.tag = f.a.tag ∧ e.Near f ∧ f.a.depth < e.a.depth) ∧
  e.a.slot < e.a.total ∧
  (e.a.slot = 0 ∨ ∃ f ∈ E, e.a.tag = f.a.tag ∧ f.a.slot + 1 = e.a.slot) ∧
  (e.a.slot + 1 = e.a.total ∨ ∃ f ∈ E, e.a.tag = f.a.tag ∧ e.a.slot + 1 = f.a.slot)

private def entryOk (R S : ℕ) (L : ℕ → ℕ → ℕ) (E : Set Entry) (e : Entry) : Prop :=
  e.r < R ∧ e.c < S ∧
  (e.r + 1 = R ∨ ∃ f ∈ E, e.r + 1 = f.r ∧ e.c = f.c) ∧
  (e.c + 1 = S ∨ ∃ f ∈ E, e.r = f.r ∧ e.c + 1 = f.c) ∧
  e.a.Clue (L e.r e.c) ∧ (∀ f ∈ E, e.Pair f) ∧ Steps E e ∧ NoPool E e

private def Check (R S : ℕ) (L : ℕ → ℕ → ℕ) (E : Set Entry) : Prop :=
  (∃ e ∈ E, e.r = 0 ∧ e.c = 0) ∧ ∀ e ∈ E, entryOk R S L E e

private theorem Check.table {L : ℕ → ℕ → ℕ} {E : Set Entry}
    (h : Check (rows i) (cols i) L E) : ∃ m : Cell i → Mark, E = Set.range (record m) := by
  have cover (r c : ℕ) (hr : r < rows i) (hc : c < cols i) : ∃ a, Entry.mk r c a ∈ E := by
    induction c with
    | zero =>
      induction r with
      | zero =>
        obtain ⟨⟨u,v,a⟩, he, rfl, rfl⟩ := h.1
        exact ⟨a, he⟩
      | succ r ih =>
        obtain ⟨a, ha⟩ := ih (by omega)
        rcases (h.2 _ ha).2.2.1 with last | ⟨⟨u,v,d⟩, hd, hu, hv⟩
        · exact (hr.ne last).elim
        change r + 1 = u at hu
        change 0 = v at hv
        exact ⟨d, hu.symm ▸ hv.symm ▸ hd⟩
    | succ c ih =>
      obtain ⟨a, ha⟩ := ih (by omega)
      rcases (h.2 _ ha).2.2.2.1 with last | ⟨⟨u,v,d⟩, hd, hu, hv⟩
      · exact (hc.ne last).elim
      change r = u at hu
      change c + 1 = v at hv
      exact ⟨d, hu.symm ▸ hv.symm ▸ hd⟩
  choose m hm using fun x : Cell i => cover x.1 x.2 x.1.isLt x.2.isLt
  refine ⟨m, Set.ext fun e => ⟨fun he => ?_, ?_⟩⟩
  · let x : Cell i := (⟨e.r, (h.2 _ he).1⟩, ⟨e.c, (h.2 _ he).2.1⟩)
    have eq : e.a = m x := ((h.2 _ he).2.2.2.2.2.1 _ (hm x)).1 rfl rfl
    exact ⟨x, congrArg (Entry.mk e.r e.c) eq.symm⟩
  · rintro ⟨x, rfl⟩
    exact hm x

private theorem Check.sound {L : ℕ → ℕ → ℕ} {E : Set Entry}
    (h : Check (rows i) (cols i) L E) (hl : ∀ x : Cell i, L x.1 x.2 = label i x) :
    NurikabeFeasible i := by
  obtain ⟨m, rfl⟩ := h.table
  let p : Filling := fun r c => if hr : r < rows i then
    if hc : c < cols i then decide ((m (⟨r, hr⟩, ⟨c, hc⟩)).tag = 0) else false else false
  have col (x : Cell i) : (m x).tag = 0 ↔ p x.1 x.2 = true := by
    simp [p]
  have test (x : Cell i) := (h.2 _ (Set.mem_range_self (f := record m) x)).2.2.2.2
  have pairs (x y : Cell i) := (test x).2.1 _ (Set.mem_range_self y)
  have steps (x : Cell i) := (test x).2.2.1
  refine ⟨p, Marked.solves (m := m) ⟨col, fun x => (hl x) ▸ (test x).1, ?_, ?_⟩⟩
  · intro b
    have sameColour (x : Painted i p b) (y : Cell i) (t : (m x.val).tag = (m y).tag) :
        p y.1 y.2 = b := by
      have eq := (col y).symm.trans ((congrArg (· = 0) t.symm).to_iff.trans (col x.val))
      rw [x.property] at eq
      exact Bool.eq_iff_iff.mpr eq
    refine ⟨?_, ?_, ?_, fun x => (steps x.val).2.1, ?_, ?_⟩
    · intro x y adj
      cases b with
      | true => exact ((col _).mpr x.property).trans ((col _).mpr y.property).symm
      | false =>
        exact (pairs x.val y.val).2.1 (near_iff.mpr adj)
          (fun z => Bool.false_ne_true (x.property.symm.trans ((col _).mp z)))
          (fun z => Bool.false_ne_true (y.property.symm.trans ((col _).mp z)))
    · intro x y t
      obtain ⟨sz, slot, root⟩ := (pairs x.val y.val).2.2 t
      have eq : (x.val.1.val = y.val.1.val ∧ x.val.2.val = y.val.2.val) → x = y :=
        fun e => Subtype.ext (Prod.ext (Fin.ext e.1) (Fin.ext e.2))
      exact ⟨sz, fun s => eq (slot s), fun d d' => eq (root d d')⟩
    · intro x
      rcases (steps x.val).1 with z | ⟨_, ⟨y, rfl⟩, t, adj, d⟩
      · exact Or.inl z
      exact Or.inr ⟨⟨y, sameColour x y t⟩, near_iff.mp adj, d⟩
    · intro x
      rcases (steps x.val).2.2.1 with z | ⟨_, ⟨y, rfl⟩, t, s⟩
      · exact Or.inl z
      exact Or.inr ⟨⟨y, sameColour x y t⟩, t, s⟩
    · intro x
      rcases (steps x.val).2.2.2 with z | ⟨_, ⟨y, rfl⟩, t, s⟩
      · exact Or.inl z
      exact Or.inr ⟨⟨y, sameColour x y t⟩, t, s⟩
  · rintro r c hr hc ⟨a, b, d, e⟩
    have black (u v : ℕ) (hu : u < rows i) (hv : v < cols i) (hp : p u v = true) :
        BlackAt (Set.range (record m)) u v :=
      ⟨_, ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl⟩, (col _).mpr hp, rfl, rfl⟩
    let x : Cell i := (⟨r, by omega⟩, ⟨c, by omega⟩)
    exact (test x).2.2.2 ⟨(col x).mpr a, black r _ (by omega) hc b,
      black _ c hr (by omega) d, black _ _ hr hc e⟩

private theorem Marked.complete {m : Cell i → Mark} (h : Marked i p m) (hw : WellFormed i)
    {L : ℕ → ℕ → ℕ} (hl : ∀ x : Cell i, L x.1 x.2 = label i x) :
    Check (rows i) (cols i) L (Set.range (record m)) := by
  refine ⟨⟨_, ⟨(⟨0, hw.1⟩, ⟨0, hw.2.1⟩), rfl⟩, rfl, rfl⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  let b := p x.1 x.2
  let u : Painted i p b := ⟨x, rfl⟩
  have g := h.valid b
  refine ⟨x.1.isLt, x.2.isLt, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases (Nat.succ_le_of_lt x.1.isLt).eq_or_lt with z | l
    · exact Or.inl z
    exact Or.inr ⟨_, ⟨(⟨_, l⟩, x.2), rfl⟩, rfl, rfl⟩
  · rcases (Nat.succ_le_of_lt x.2.isLt).eq_or_lt with z | l
    · exact Or.inl z
    exact Or.inr ⟨_, ⟨(x.1, ⟨_, l⟩), rfl⟩, rfl, rfl⟩
  · exact (hl x).symm ▸ h.clue x
  · rintro _ ⟨y, rfl⟩
    refine ⟨fun hr hc => congrArg m (Prod.ext (Fin.ext hr) (Fin.ext hc)), ?_, ?_⟩
    · intro adj a d
      have hx := Bool.eq_false_iff.mpr (mt (h.colour x).mpr a)
      have hy := Bool.eq_false_iff.mpr (mt (h.colour y).mpr d)
      exact (h.valid false).edge ⟨x, hx⟩ ⟨y, hy⟩ (near_iff.mp adj)
    · intro t
      have hy : p y.1 y.2 = b := Bool.eq_iff_iff.mpr ((h.colour y).symm.trans
        ((congrArg (· = 0) (show (m x).tag = (m y).tag from t).symm).to_iff.trans (h.colour x)))
      let v : Painted i p b := ⟨y, hy⟩
      obtain ⟨sz, slot, root⟩ := g.same u v t
      have eq (e : u = v) : x.1.val = y.1.val ∧ x.2.val = y.2.val := by
        have exy : x = y := congrArg Subtype.val e
        rw [exy]
        exact ⟨rfl, rfl⟩
      exact ⟨sz, fun s => eq (slot s), fun a d => eq (root a d)⟩
  · refine ⟨?_, g.bound u, ?_, ?_⟩
    · rcases g.parent u with z | ⟨v, adj, d⟩
      · exact Or.inl z
      exact Or.inr ⟨_, ⟨v.val, rfl⟩, g.edge _ _ adj, near_iff.mpr adj, d⟩
    · rcases g.prev u with z | ⟨v, t, s⟩
      · exact Or.inl z
      exact Or.inr ⟨_, ⟨v.val, rfl⟩, t, s⟩
    · rcases g.next u with z | ⟨v, t, s⟩
      · exact Or.inl z
      exact Or.inr ⟨_, ⟨v.val, rfl⟩, t, s⟩
  · have black {r c : ℕ} (a : BlackAt (Set.range (record m)) r c) :
        r < rows i ∧ c < cols i ∧ p r c = true := by
      obtain ⟨_, ⟨y, rfl⟩, ht, rfl, rfl⟩ := a
      exact ⟨y.1.isLt, y.2.isLt, (h.colour y).mp ht⟩
    rintro ⟨a, d, e, f⟩
    exact h.square _ _ (black f).1 (black f).2.1
      ⟨(h.colour x).mp a, (black d).2.2, (black e).2.2, (black f).2.2⟩

/-! ### Decoded certificates

The board supplies the dimensions and the labels. Each row of the certificate supplies the
coordinates of one cell and its four marks. Repeated records do not change the set checked.
-/

private abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

private def readEntry (q : Row) : Entry :=
  ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2⟩

private def writeEntry (e : Entry) : Row :=
  (e.r, e.c, e.a.tag, e.a.depth, e.a.slot, e.a.total)

private def table (w : List Row) : Set Entry := readEntry '' {q | q ∈ w}

private def accepts (i : NurikabeInstance) (w : List Row) : Prop :=
  WellFormed i ∧ Check (rows i) (cols i) (fun r c => (i.getD r []).getD c 0) (table w)

private theorem complete {x : List Bool} (hx : bitDecode x = some i) (hw : WellFormed i)
    (h : Solves i p) : ∃ w, accepts i w ∧ (bitEncode w).length ≤ 40 * (x.length + 1) ^ 2 := by
  obtain ⟨m, hm, small⟩ := marked_of_solves h
  let w := (Finset.univ : Finset (Cell i)).toList.map (writeEntry ∘ record m)
  refine ⟨w, ⟨hw, ?_⟩, ?_⟩
  · have eq : table w = Set.range (record m) := by
      ext e
      simp [table, w, Set.mem_range, readEntry, writeEntry]
    rw [eq]
    exact hm.complete hw (fun _ => rfl)
  have cells : rows i * cols i ≤ x.length := by
    have H := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hx
    have e : i.map List.length = i.map (fun _ => cols i) :=
      List.map_congr_left fun l hl => hw.2.2 l hl
    rwa [e, List.map_const', List.sum_replicate_nat] at H
  have hr := (Nat.le_mul_of_pos_right _ hw.2.1).trans cells
  have hc := (Nat.le_mul_of_pos_left _ hw.1).trans cells
  have cap : Nat.card (Cell i) ≤ x.length := by
    simpa [Cell, Nat.card_prod] using cells
  have len : w.length ≤ x.length := by simpa [w, Nat.card_eq_fintype_card] using cap
  have bound := length_bitEncode_list_le (l := w) (m := 11 * x.length + 5) (by
    intro e he
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp he
    obtain ⟨t, d, s, n⟩ := small v
    have sz {k : ℕ} (hk : k ≤ x.length) := (size_le_self k).trans hk
    have ht := sz (t.trans cap)
    have hd := sz (d.trans cap)
    have hs := sz (s.trans cap)
    have hn := sz (n.trans cap)
    have hu := sz (v.1.isLt.le.trans hr)
    have hv := sz (v.2.isLt.le.trans hc)
    simp only [Function.comp_apply, writeEntry, record, length_bitEncode_prod,
      BinaryNatEncoding.length_bitEncode]
    omega)
  refine (bound.trans (Nat.mul_le_mul_right _ len)).trans ?_
  nlinarith

/-! ### Polynomial-time checks on records -/

section Tests

variable {Γ : Type} [BitstringEncoding Γ] {e f : Γ → Entry}

private structure Fields (e : Γ → Entry) : Prop where
  r : Readable fun s => (e s).r
  c : Readable fun s => (e s).c
  tag : Readable fun s => (e s).a.tag
  depth : Readable fun s => (e s).a.depth
  slot : Readable fun s => (e s).a.slot
  total : Readable fun s => (e s).a.total

private theorem fields {q : Γ → Row} (h : Readable q) : Fields (fun s => readEntry (q s)) :=
  ⟨h.fst, h.snd.fst, h.snd.snd.fst, h.snd.snd.snd.fst, h.snd.snd.snd.snd.fst,
    h.snd.snd.snd.snd.snd⟩

private theorem Fields.near (u : Fields e) (v : Fields f) : Test fun s => (e s).Near (f s) :=
  (((Test.eq (u.r.add (.const 1)) v.r).or (Test.eq (v.r.add (.const 1)) u.r)).and
    (Test.eq u.c v.c)).or (((Test.eq (u.c.add (.const 1)) v.c).or
      (Test.eq (v.c.add (.const 1)) u.c)).and (Test.eq u.r v.r))

private theorem Fields.clue {a : Γ → ℕ} (u : Fields e) (hl : Readable a) :
    Test fun s => (e s).a.Clue (a s) :=
  (((Test.eq u.tag (.const 0)).or (Test.eq u.depth (.const 0)).not).imp
    (Test.eq hl (.const 0))).and ((Test.eq u.tag (.const 0)).not.imp
      ((Test.eq u.depth (.const 0)).imp (Test.eq hl u.total)))

private theorem Fields.pair (u : Fields e) (v : Fields f) : Test fun s => (e s).Pair (f s) := by
  have eq : Test fun s => (e s).a = (f s).a := by
    have ext (x y : Mark) : x = y ↔ x.tag = y.tag ∧ x.depth = y.depth ∧
        x.slot = y.slot ∧ x.total = y.total := by cases x; cases y; simp
    simp only [ext]
    exact (Test.eq u.tag v.tag).and ((Test.eq u.depth v.depth).and ((Test.eq u.slot v.slot).and
      (Test.eq u.total v.total)))
  have same := (Test.eq u.r v.r).and (Test.eq u.c v.c)
  have tags := Test.eq u.tag v.tag
  exact ((Test.eq u.r v.r).imp ((Test.eq u.c v.c).imp eq)).and
    (((u.near v).imp ((Test.eq u.tag (.const 0)).not.imp
      ((Test.eq v.tag (.const 0)).not.imp tags))).and
      (tags.imp ((Test.eq u.total v.total).and (((Test.eq u.slot v.slot).imp same).and
        ((Test.eq u.depth (.const 0)).imp ((Test.eq v.depth (.const 0)).imp same))))))

private theorem testRow {b : Γ → NurikabeInstance} {w : Γ → List Row} {q : Γ → Row}
    (hb : Readable b) (hc : Readable fun s => cols (b s)) (hw : Readable w) (hq : Readable q) :
    Test fun s => entryOk (rows (b s)) (cols (b s)) (fun r c => ((b s).getD r []).getD c 0)
      (table (w s)) (readEntry (q s)) := by
  have u := fields hq
  have a := fields (hq.lift (β := Row))
  have d := fields (Readable.input (Γ := Γ × Row)).snd
  have down := Test.eq (a.r.add (.const 1)) d.r
  have right := Test.eq (a.c.add (.const 1)) d.c
  have row := Test.eq a.r d.r
  have col := Test.eq a.c d.c
  have tag := Test.eq a.tag d.tag
  have black := Test.eq d.tag (.const 0)
  unfold entryOk Steps NoPool BlackAt
  simp only [table, Set.exists_mem_image, Set.forall_mem_image, Set.mem_ofPred_eq]
  apply Test.and (Test.lt u.r hb.len)
  apply Test.and (Test.lt u.c hc)
  apply Test.and
  · apply Test.or (Test.eq (u.r.add (.const 1)) hb.len)
    exact Test.ex hw (down.and col)
  apply Test.and
  · apply Test.or (Test.eq (u.c.add (.const 1)) hc)
    exact Test.ex hw (row.and right)
  apply Test.and (u.clue ((hb.get u.r []).get u.c 0))
  apply Test.and (Test.all hw (a.pair d))
  apply Test.and
  · apply Test.and
    · apply Test.or (Test.eq u.depth (.const 0))
      exact Test.ex hw (tag.and ((a.near d).and (Test.lt d.depth a.depth)))
    apply Test.and (Test.lt u.slot u.total)
    apply Test.and
    · apply Test.or (Test.eq u.slot (.const 0))
      exact Test.ex hw (tag.and (Test.eq (d.slot.add (.const 1)) a.slot))
    · apply Test.or (Test.eq (u.slot.add (.const 1)) u.total)
      exact Test.ex hw (tag.and (Test.eq (a.slot.add (.const 1)) d.slot))
  · apply Test.not
    apply Test.and (Test.eq u.tag (.const 0))
    apply Test.and (Test.ex hw (black.and (row.and right)))
    apply Test.and (Test.ex hw (black.and (down.and col)))
    exact Test.ex hw (black.and (down.and right))

end Tests

private theorem testAccepts : Test fun s : NurikabeInstance × List Row => accepts s.1 s.2 := by
  have h := Readable.input (Γ := NurikabeInstance × List Row)
  have hc : Readable fun s : NurikabeInstance × List Row => cols s.1 := by
    have eq (i : NurikabeInstance) : cols i = (i.getD 0 []).length := by cases i <;> rfl
    simp only [eq]
    exact (h.fst.get (.const 0) []).len
  unfold accepts WellFormed Check
  simp only [table, Set.exists_mem_image, Set.forall_mem_image, Set.mem_ofPred_eq]
  apply Test.and
  · apply Test.and (Test.lt (.const 0) h.fst.len)
    apply Test.and (Test.lt (.const 0) hc)
    apply Test.all h.fst
    exact Test.eq Readable.input.snd.len hc.lift
  apply Test.and
  · apply Test.ex h.snd
    exact (Test.eq Readable.input.snd.fst (.const 0)).and
      (Test.eq Readable.input.snd.snd.fst (.const 0))
  · apply Test.all h.snd
    exact testRow h.fst.lift hc.lift h.snd.lift Readable.input.snd

/-- **NURIKABE belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem nurikabe_mem_NP :
    nurikabeDec ∈ Cslib.Complexity.NP := by
  have hn := polyDecodable_nat
  have hp := polyDecodable_prod hn hn
  have hr : PolyDecodable Row := polyDecodable_prod hn (polyDecodable_prod hn
    (polyDecodable_prod hn (polyDecodable_prod hn hp)))
  refine DecodedInputTests.mem_NP_of_checks (good := fun i => WellFormed i ∧ NurikabeFeasible i)
    (check := accepts) (polyDecodable_list (polyDecodable_list hn)) (polyDecodable_list hr)
    (Polynomial.C 40 * (Polynomial.X + 1) ^ 2) (fun x => ?_) testAccepts
    (fun _ _ h => ⟨h.1, h.2.sound (fun _ => rfl)⟩) (fun _ _ hx h => ?_)
  · cases hx : bitDecode (α := NurikabeInstance) x <;> simp [nurikabeDec, hx]
  · obtain ⟨hw, p, hs⟩ := h
    simpa using complete hx hw hs

end MetaMathlibExt.Complexity.NPComplete.Nurikabe
