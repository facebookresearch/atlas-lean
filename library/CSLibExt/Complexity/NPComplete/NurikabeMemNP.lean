/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.NurikabeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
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
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse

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

/-! ### Reading a certificate

Certificate fields are read by total functions. A broken outer list gives no records, and a
broken record can only supply six numbers subject to the very same tests. The board, unlike
the witness, must decode under the specified encoding.
-/

private abbrev Word := List Bool

private def readEntry (q : Word) : Entry :=
  let u := afterFrame q
  let v := afterFrame u
  let w := afterFrame v
  let z := afterFrame w
  ⟨decodeNat (firstFrame q), decodeNat (firstFrame u), decodeNat (firstFrame v),
    decodeNat (firstFrame w), decodeNat (firstFrame z), decodeNat (afterFrame z)⟩

private def table (w : Word) : Set Entry :=
  {e | ∃ q ∈ (undelimitBlocks w).getD [], readEntry q = e}

private def lookup (x : Word) (r c : ℕ) : ℕ :=
  decodeNat (frameAt (encodeNat c) (frameAt (encodeNat r) x))

private theorem lookup_eq {x : Word} (hx : bitDecode x = some i) (hw : WellFormed i)
    (u : Cell i) : lookup x u.1 u.2 = label i u := by
  have er : decodeNat (encodeNat u.1) = u.1.val := Option.some.inj (bitDecode_bitEncode u.1.val)
  have ec : decodeNat (encodeNat u.2) = u.2.val := Option.some.inj (bitDecode_bitEncode u.2.val)
  have hr : u.1.val < i.length := u.1.isLt
  have hc : u.2.val < i[u.1.val].length := by
    rw [hw.2.2 _ (List.getElem_mem hr)]
    exact u.2.isLt
  have row := frameAt_decode hx (j := encodeNat u.1) (er.symm ▸ hr)
  simp only [er] at row
  have col := frameAt_decode row (j := encodeNat u.2) (ec.symm ▸ hc)
  simp only [ec] at col
  rw [label, List.getD_eq_getElem _ _ hr, List.getD_eq_getElem _ _ hc]
  exact Option.some.inj col

open Classical in
private noncomputable def flag (P : Prop) : Bool := decide P

private theorem flag_iff (P : Prop) : flag P = true ↔ P := by simp [flag]

private def shape (x a b : Word) : Bool :=
  frameCountEq a x && !a.isEmpty && !b.isEmpty && allF frameCountEq b x

private theorem shape_iff {x : Word} (hx : bitDecode x = some i) (a b : Word) :
    shape x a b = true ↔ WellFormed i ∧ rows i = decodeNat a ∧ cols i = decodeNat b := by
  have all : allF frameCountEq b x = i.all (fun l => decide (l.length = decodeNat b)) :=
    allF_decode hx fun _ _ h => frameCountEq_decode h _
  have pos (q : Word) : (!q.isEmpty) = true ↔ 0 < decodeNat q := by
    rw [Nat.pos_iff_ne_zero, Ne, decodeNat_eq_zero_iff]
    cases q <;> simp
  unfold shape
  rw [all, frameCountEq_decode hx]
  simp only [Bool.and_eq_true, pos, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨hr, ha⟩, hb⟩, hs⟩
    have hc : cols i = decodeNat b := by
      cases i with
      | nil => simp at hr; omega
      | cons l ls => exact hs l (by simp)
    have hr' : rows i = decodeNat a := hr
    exact ⟨⟨hr'.symm ▸ ha, hc.symm ▸ hb, fun l hl => (hs l hl).trans hc.symm⟩, hr, hc⟩
  · rintro ⟨⟨hr, hc, hs⟩, r, c⟩
    exact ⟨⟨⟨r, r ▸ hr⟩, c ▸ hc⟩, fun l hl => (hs l hl).trans c⟩

private def accepts (x a b w : Word) : Prop :=
  Check (decodeNat a) (decodeNat b) (lookup x) (table w)

private noncomputable def verify (q : Word × Word) : Bool :=
  let a := firstFrame q.2
  let b := firstFrame (afterFrame q.2)
  let w := afterFrame (afterFrame q.2)
  (bitDecode (α := NurikabeInstance) q.1).isSome && shape q.1 a b && flag (accepts q.1 a b w)

private theorem verify_iff {x : Word} (hx : bitDecode x = some i) (w : Word) :
    verify (x, w) = true ↔ WellFormed i ∧ rows i = decodeNat (firstFrame w) ∧
      cols i = decodeNat (firstFrame (afterFrame w)) ∧
      Check (rows i) (cols i) (lookup x) (table (afterFrame (afterFrame w))) := by
  simp only [verify, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true, shape_iff hx,
    flag_iff, accepts]
  exact ⟨fun ⟨⟨hw, a, b⟩, h⟩ => ⟨hw, a, b, a.symm ▸ b.symm ▸ h⟩,
    fun ⟨hw, a, b, h⟩ => ⟨⟨hw, a, b⟩, a ▸ b ▸ h⟩⟩

/-! ### A polynomial bound on honest certificates -/

private def writeEntry (e : Entry) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (e.r, e.c, e.a.tag, e.a.depth, e.a.slot, e.a.total)

private theorem read_write (e : Entry) : readEntry (bitEncode (writeEntry e)) = e := by
  have dn (n : ℕ) : decodeNat (bitEncode n) = n := Option.some.inj (bitDecode_bitEncode n)
  have enc {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
      bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
  simp only [readEntry, writeEntry, enc, firstFrame_delimit, afterFrame_delimit, dn]

private noncomputable def certificate (m : Cell i → Mark) :=
  (rows i, cols i, (Finset.univ : Finset (Cell i)).toList.map (writeEntry ∘ record m))

private theorem certificate_ok {x : Word} (hx : bitDecode x = some i) (hw : WellFormed i)
    {m : Cell i → Mark} (hm : Marked i p m) : verify (x, bitEncode (certificate m)) = true := by
  let l := (Finset.univ : Finset (Cell i)).toList.map (writeEntry ∘ record m)
  have eq : table (bitEncode l) = Set.range (record m) := by
    change table (((l.map bitEncode).map delimit).flatten) = _
    unfold table
    rw [undelimitBlocks_flatten_delimit]
    ext e
    simp [l, read_write, Set.mem_range]
  rw [verify_iff hx]
  have enc : bitEncode (certificate m) = delimit (bitEncode (rows i)) ++
      (delimit (bitEncode (cols i)) ++ bitEncode l) := rfl
  simp only [enc, firstFrame_delimit, afterFrame_delimit, eq]
  exact ⟨hw, (Option.some.inj (bitDecode_bitEncode (rows i))).symm,
    (Option.some.inj (bitDecode_bitEncode (cols i))).symm, hm.complete hw (lookup_eq hx hw)⟩

private theorem certificate_length {x : Word} (hx : bitDecode x = some i) (hw : WellFormed i)
    {m : Cell i → Mark} (hm : ∀ v, (m v).Small (Nat.card (Cell i))) :
    (bitEncode (certificate m)).length ≤ 40 * (x.length + 1) ^ 2 := by
  have cells : rows i * cols i ≤ x.length := by
    have H := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hx
    have e : i.map List.length = i.map (fun _ => cols i) :=
      List.map_congr_left fun l hl => hw.2.2 l hl
    rwa [e, List.map_const', List.sum_replicate_nat] at H
  have hr := (Nat.le_mul_of_pos_right _ hw.2.1).trans cells
  have hc := (Nat.le_mul_of_pos_left _ hw.1).trans cells
  have cap : Nat.card (Cell i) ≤ x.length := by
    simpa [Cell, Nat.card_prod] using cells
  have sz {n : ℕ} (hn : n ≤ x.length) : (bitEncode n).length ≤ x.length := by
    change (encodeNat n).length ≤ _
    rw [BinaryNatEncoding.length_encodeNat]
    exact Nat.size_le.mpr (hn.trans_lt Nat.lt_two_pow_self)
  have enc {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
      (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
    change (delimit (bitEncode a) ++ bitEncode b).length = _
    rw [List.length_append, length_delimit]
  let l := (Finset.univ : Finset (Cell i)).toList.map (writeEntry ∘ record m)
  have len : l.length ≤ x.length := by simpa [l, Nat.card_eq_fintype_card] using cap
  have env := MaximumWeightConnectedSubgraph.length_encode_list_le (11 * x.length + 5) l (by
    intro e he
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp he
    obtain ⟨t, d, s, n⟩ := hm v
    have ht := sz (t.trans cap)
    have hd := sz (d.trans cap)
    have hs := sz (s.trans cap)
    have hn := sz (n.trans cap)
    have hu := sz (v.1.isLt.le.trans hr)
    have hv := sz (v.2.isLt.le.trans hc)
    simp only [Function.comp_apply, writeEntry, record, enc]
    omega)
  have le := env.trans (Nat.mul_le_mul_right _ len)
  have r := sz hr
  have c := sz hc
  change (bitEncode (rows i, cols i, l)).length ≤ _
  rw [enc, enc]
  nlinarith

/-! ### Compiling the local predicates to polynomial-time tests

`Scalar` keeps the raw payload of a number existential: comparisons, successor tests and
lookups do not require a canonical representation. `Test` only concerns Boolean answers.
-/

private def Test (P : Word → Prop) : Prop := IsPolyTime (fun s => flag (P s))

private def Scalar (n : Word → ℕ) : Prop :=
  ∃ f : Word → Word, IsPolyTime f ∧ ∀ s, decodeNat (f s) = n s

section Tests

variable {P Q : Word → Prop} {a b : Word → ℕ} {X Y : Word → Word}

private theorem Test.of_bool {f : Word → Bool} (h : IsPolyTime f) (e : ∀ s, f s = true ↔ P s) :
    Test P := by
  have hf : f = fun s => flag (P s) := funext fun s =>
    Bool.eq_iff_iff.mpr ((e s).trans (flag_iff _).symm)
  rw [hf] at h
  exact h

private theorem Test.and (hp : Test P) (hq : Test Q) : Test (fun s => P s ∧ Q s) :=
  .of_bool (IsPolyTime.combine Bool.and hp hq) fun s => by simp only [Bool.and_eq_true, flag_iff]

private theorem Test.or (hp : Test P) (hq : Test Q) : Test (fun s => P s ∨ Q s) :=
  .of_bool (IsPolyTime.combine Bool.or hp hq) fun s => by simp only [Bool.or_eq_true, flag_iff]

private theorem Test.neg (hp : Test P) : Test (fun s => ¬ P s) :=
  .of_bool (polyNotB hp) fun s => by simp [← Bool.not_eq_true, flag_iff]

private theorem Test.imp (hp : Test P) (hq : Test Q) : Test (fun s => P s → Q s) := by
  simpa only [imp_iff_not_or] using hp.neg.or hq

private theorem Scalar.raw (hx : IsPolyTime X) : Scalar (fun s => decodeNat (X s)) :=
  ⟨X, hx, fun _ => rfl⟩

private theorem Scalar.zero : Scalar (fun _ => 0) :=
  ⟨_, polyConst [], fun _ => (decodeNat_eq_zero_iff []).mpr rfl⟩

private theorem Scalar.eq (ha : Scalar a) (hb : Scalar b) : Test (fun s => a s = b s) := by
  obtain ⟨f, hf, ef⟩ := ha
  obtain ⟨g, hg, eg⟩ := hb
  exact .of_bool (polyNatEq hf hg) fun s => by simp [ef, eg]

private theorem Scalar.lt (ha : Scalar a) (hb : Scalar b) : Test (fun s => a s < b s) := by
  obtain ⟨f, hf, ef⟩ := ha
  obtain ⟨g, hg, eg⟩ := hb
  exact .of_bool (polyNatLt hf hg) fun s => by simp [ef, eg]

private theorem Scalar.step (ha : Scalar a) (hb : Scalar b) : Test (fun s => a s + 1 = b s) := by
  obtain ⟨f, hf, ef⟩ := ha
  obtain ⟨g, hg, eg⟩ := hb
  exact .of_bool (MaximumWeightConnectedSubgraph.polyNatAdd hf (polyConst (bitEncode 1)) hg)
    fun s => by simp [ef, eg]

private theorem Scalar.lookup (hx : IsPolyTime X) (ha : Scalar a) (hb : Scalar b) :
    Scalar (fun s => Nurikabe.lookup (X s) (a s) (b s)) := by
  obtain ⟨f, hf, ef⟩ := ha
  obtain ⟨g, hg, eg⟩ := hb
  have dn (n : ℕ) : decodeNat (encodeNat n) = n := Option.some.inj (bitDecode_bitEncode n)
  refine ⟨_, polyFrameAt hg (polyFrameAt hf hx), fun s => ?_⟩
  simp only [Nurikabe.lookup, frameAt, dn, ef, eg]

-- The context and the searched list may both depend on the input. The inner test receives
-- the context followed by the raw record, so no enumeration of binary indices is involved.
private theorem searchTable (R : Word → Entry → Prop)
    (hr : Test fun s => R (firstFrame s) (readEntry (afterFrame s)))
    (hx : IsPolyTime X) (hy : IsPolyTime Y) :
    Test fun s => ∃ e ∈ table (Y s), R (X s) e := by
  refine Test.of_bool (polyAnyF (P := fun c q => flag (R c (readEntry q))) hr hx hy) ?_
  intro s
  cases h : undelimitBlocks (Y s) <;> simp [anyF, table, h, flag_iff]

private theorem scanTable (R : Word → Entry → Prop)
    (hr : Test fun s => R (firstFrame s) (readEntry (afterFrame s)))
    (hx : IsPolyTime X) (hy : IsPolyTime Y) :
    Test fun s => ∀ e ∈ table (Y s), R (X s) e := by
  simpa only [not_exists, not_and, not_not] using
    (searchTable (fun c e => ¬ R c e) hr.neg hx hy).neg

private structure Fields (e : Word → Entry) : Prop where
  r : Scalar fun s => (e s).r
  c : Scalar fun s => (e s).c
  tag : Scalar fun s => (e s).a.tag
  depth : Scalar fun s => (e s).a.depth
  slot : Scalar fun s => (e s).a.slot
  total : Scalar fun s => (e s).a.total

private theorem fields (hx : IsPolyTime X) : Fields (fun s => readEntry (X s)) := by
  have hu := hx.comp polyAfterFrame
  have hv := hu.comp polyAfterFrame
  have hw := hv.comp polyAfterFrame
  have hz := hw.comp polyAfterFrame
  exact ⟨.raw (hx.comp polyFirstFrame), .raw (hu.comp polyFirstFrame),
    .raw (hv.comp polyFirstFrame), .raw (hw.comp polyFirstFrame),
    .raw (hz.comp polyFirstFrame), .raw (hz.comp polyAfterFrame)⟩

variable {e f : Word → Entry}

private theorem Fields.near (u : Fields e) (v : Fields f) : Test fun s => (e s).Near (f s) :=
  (((u.r.step v.r).or (v.r.step u.r)).and (u.c.eq v.c)).or
    (((u.c.step v.c).or (v.c.step u.c)).and (u.r.eq v.r))

private theorem Fields.clue (u : Fields e) (hl : Scalar a) : Test fun s => (e s).a.Clue (a s) :=
  (((u.tag.eq .zero).or (u.depth.eq .zero).neg).imp (hl.eq .zero)).and
    ((u.tag.eq .zero).neg.imp ((u.depth.eq .zero).imp (hl.eq u.total)))

private theorem Fields.pair (u : Fields e) (v : Fields f) : Test fun s => (e s).Pair (f s) := by
  have eq : Test fun s => (e s).a = (f s).a := by
    have ext (x y : Mark) : x = y ↔ x.tag = y.tag ∧ x.depth = y.depth ∧
        x.slot = y.slot ∧ x.total = y.total := by cases x; cases y; simp
    simp only [ext]
    exact (u.tag.eq v.tag).and ((u.depth.eq v.depth).and ((u.slot.eq v.slot).and
      (u.total.eq v.total)))
  have same := (u.r.eq v.r).and (u.c.eq v.c)
  exact ((u.r.eq v.r).imp ((u.c.eq v.c).imp eq)).and
    (((u.near v).imp ((u.tag.eq .zero).neg.imp ((v.tag.eq .zero).neg.imp (u.tag.eq v.tag)))).and
      ((u.tag.eq v.tag).imp ((u.total.eq v.total).and (((u.slot.eq v.slot).imp same).and
        ((u.depth.eq .zero).imp ((v.depth.eq .zero).imp same))))))

end Tests

section Compile

variable {X A B W U : Word → Word}

private theorem testSteps (hu : IsPolyTime U) (hw : IsPolyTime W) :
    Test fun s => Steps (table (W s)) (readEntry (U s)) := by
  have u := fields hu
  have a := fields polyFirstFrame
  have d := fields polyAfterFrame
  have par := searchTable (fun q f => (readEntry q).a.tag = f.a.tag ∧
      (readEntry q).Near f ∧ f.a.depth < (readEntry q).a.depth)
    ((a.tag.eq d.tag).and ((a.near d).and (d.depth.lt a.depth))) hu hw
  have prev := searchTable (fun q f => (readEntry q).a.tag = f.a.tag ∧
      f.a.slot + 1 = (readEntry q).a.slot)
    ((a.tag.eq d.tag).and (d.slot.step a.slot)) hu hw
  have next := searchTable (fun q f => (readEntry q).a.tag = f.a.tag ∧
      (readEntry q).a.slot + 1 = f.a.slot)
    ((a.tag.eq d.tag).and (a.slot.step d.slot)) hu hw
  exact ((u.depth.eq .zero).or par).and ((u.slot.lt u.total).and
    (((u.slot.eq .zero).or prev).and ((u.slot.step u.total).or next)))

private theorem testPool (hu : IsPolyTime U) (hw : IsPolyTime W) :
    Test fun s => NoPool (table (W s)) (readEntry (U s)) := by
  have a := fields polyFirstFrame
  have d := fields polyAfterFrame
  have black := d.tag.eq .zero
  have right := searchTable (fun q f => f.a.tag = 0 ∧
      (readEntry q).r = f.r ∧ (readEntry q).c + 1 = f.c)
    (black.and ((a.r.eq d.r).and (a.c.step d.c))) hu hw
  have down := searchTable (fun q f => f.a.tag = 0 ∧
      (readEntry q).r + 1 = f.r ∧ (readEntry q).c = f.c)
    (black.and ((a.r.step d.r).and (a.c.eq d.c))) hu hw
  have diag := searchTable (fun q f => f.a.tag = 0 ∧
      (readEntry q).r + 1 = f.r ∧ (readEntry q).c + 1 = f.c)
    (black.and ((a.r.step d.r).and (a.c.step d.c))) hu hw
  exact (((fields hu).tag.eq .zero).and (right.and (down.and diag))).neg

-- Pack the four parameters needed in the outer scan. Every inner search needs just the
-- current record and the record list, not the whole board.
private def rowTest (ctx : Word) (e : Entry) : Prop :=
  let R := decodeNat (firstFrame ctx)
  let S := decodeNat (firstFrame (afterFrame ctx))
  let x := firstFrame (afterFrame (afterFrame ctx))
  let E := table (afterFrame (afterFrame (afterFrame ctx)))
  entryOk R S (lookup x) E e

private theorem testRow : Test fun s => rowTest (firstFrame s) (readEntry (afterFrame s)) := by
  have a := fields polyFirstFrame
  have d := fields polyAfterFrame
  have hR := Scalar.raw (polyFirstFrame.comp polyFirstFrame)
  have tail := polyFirstFrame.comp polyAfterFrame
  have hS := Scalar.raw (tail.comp polyFirstFrame)
  have hx := (tail.comp polyAfterFrame).comp polyFirstFrame
  have hw := (tail.comp polyAfterFrame).comp polyAfterFrame
  have down := searchTable (fun q f => (readEntry q).r + 1 = f.r ∧ (readEntry q).c = f.c)
    ((a.r.step d.r).and (a.c.eq d.c)) polyAfterFrame hw
  have right := searchTable (fun q f => (readEntry q).r = f.r ∧ (readEntry q).c + 1 = f.c)
    ((a.r.eq d.r).and (a.c.step d.c)) polyAfterFrame hw
  have clue := d.clue (Scalar.lookup hx d.r d.c)
  have pair := scanTable (fun q f => (readEntry q).Pair f) (a.pair d) polyAfterFrame hw
  have rest := clue.and (pair.and ((testSteps polyAfterFrame hw).and (testPool polyAfterFrame hw)))
  exact (d.r.lt hR).and ((d.c.lt hS).and (((d.r.step hR).or down).and
    (((d.c.step hS).or right).and rest)))

private theorem testAccepts (hx : IsPolyTime X) (ha : IsPolyTime A) (hb : IsPolyTime B)
    (hw : IsPolyTime W) : Test fun s => accepts (X s) (A s) (B s) (W s) := by
  have d := fields polyAfterFrame
  have origin := searchTable (fun _ e => e.r = 0 ∧ e.c = 0)
    ((d.r.eq .zero).and (d.c.eq .zero)) (polyConst []) hw
  have rowsOk := scanTable rowTest testRow (polyPack ha (polyPack hb (polyPack hx hw))) hw
  simpa only [rowTest, firstFrame_delimit, afterFrame_delimit, accepts, Check] using
    origin.and rowsOk

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hy := polyAfterFrame.comp hu
  have ha := hy.comp polyFirstFrame
  have hb := (hy.comp polyAfterFrame).comp polyFirstFrame
  have hw := (hy.comp polyAfterFrame).comp polyAfterFrame
  have hd := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have hs := IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and (polyFrameCountEq ha hx) (polyNotB (ha.comp polyIsEmpty)))
    (polyNotB (hb.comp polyIsEmpty)))
    (polyAllF (P := frameCountEq) (polyFrameCountEq polyFirstFrame polyAfterFrame) hb hx)
  have h := IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and (hd _ hx) hs)
    (testAccepts hx ha hb hw)
  refine polyFromRaw h ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify, shape]

end Compile

/-- **NURIKABE belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem nurikabe_mem_NP :
    nurikabeDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 40 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := NurikabeInstance) x with
  | none => simp [nurikabeDec, hx, verify]
  | some i =>
    simp only [nurikabeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, p, h⟩
      obtain ⟨m, hm, small⟩ := marked_of_solves h
      exact ⟨bitEncode (certificate m), by simpa using certificate_length hx hw small,
        certificate_ok hx hw hm⟩
    · rintro ⟨w, _, ok⟩
      obtain ⟨hw, _, _, hc⟩ := (verify_iff hx w).mp ok
      exact ⟨hw, hc.sound (lookup_eq hx hw)⟩

end MetaMathlibExt.Complexity.NPComplete.Nurikabe
