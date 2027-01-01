/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.FibonacciHeap.Marked
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Data.List.Nodup
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Nat.Log

/-!
# Rank and amortized work of marked Fibonacci heaps

The proof follows the pointer transitions. In particular, the temporary forest during
consolidation has its parentless handles partitioned between pending inputs and occupied bins.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkedFibonacci

universe u

open scoped List
open Heap

variable {α : Type u}

private def Edge (h : Heap α) (y x : Nat) : Prop :=
  x ∈ h.live ∧ y ∈ h.children x

/-- Ownership, parent agreement, and absence of cycles for the live child pointers. -/
private structure Forest (h : Heap α) : Prop where
  nodup : ∀ x ∈ h.live, (h.children x).Nodup
  edge : ∀ {y x}, Edge h y x ↔ y ∈ h.live ∧ h.parent y = some x
  acc : ∀ x, Acc (Edge h) x

private theorem Forest.child_live {h : Heap α} (f : Forest h) {y x : Nat}
    (hx : x ∈ h.live) (hy : y ∈ h.children x) : y ∈ h.live :=
  (f.edge.mp ⟨hx, hy⟩).1

private theorem Forest.wf {h : Heap α} (f : Forest h) : WellFounded (Edge h) := ⟨f.acc⟩

private theorem Forest.empty (dummy : α) : Forest (Heap.empty dummy) where
  nodup := by simp [Heap.empty]
  edge := by simp [Edge, Heap.empty]
  acc := fun x => ⟨x, by simp [Edge, Heap.empty]⟩

private theorem acc_of_closed {r s : Nat → Nat → Prop} {P : Nat → Prop}
    (step : ∀ {y x}, s y x → P x → r y x ∧ P y) {x : Nat} (a : Acc r x) (hx : P x) : Acc s x := by
  induction a with
  | intro x _ ih => exact ⟨x, fun y hy => ih y (step hy hx).1 (step hy hx).2⟩

private theorem Forest.insert [LinearOrder α] {h : Heap α} (f : Forest h)
    {x : Nat} (k : α) (fresh : x ∉ h.live) : Forest (h.insert x k) := by
  have edgeEq : ∀ {y p}, Edge (h.insert x k) y p ↔ Edge h y p := by
    intro y p
    by_cases hp : p = x <;> simp [Edge, Heap.insert, fresh, hp]
  refine ⟨?_, ?_, fun z => Subrelation.accessible (fun ez => edgeEq.mp ez) (f.acc z)⟩
  · intro p hp
    by_cases e : p = x
    · simp [Heap.insert, e]
    · simpa [Heap.insert, e] using f.nodup p (Finset.mem_of_mem_insert_of_ne hp e)
  · intro y p
    rw [edgeEq, f.edge]
    by_cases hy : y = x <;> simp [Heap.insert, fresh, hy]

private theorem Forest.cut_edge {h : Heap α} (f : Forest h) {x p : Nat}
    (hx : x ∈ h.live) (xp : h.parent x = some p) {y q : Nat} :
    Edge (h.cut x p) y q ↔ Edge h y q ∧ y ≠ x := by
  have er : Edge h x p := f.edge.mpr ⟨hx, xp⟩
  by_cases hq : q = p
  · subst q
    simp only [Edge, Heap.cut, Function.update_self, List.Nodup.mem_erase_iff (f.nodup p er.1)]
    tauto
  · simp only [Edge, Heap.cut, Function.update_of_ne hq]
    refine ⟨fun he => ⟨he, ?_⟩, And.left⟩
    rintro rfl
    exact hq (Option.some.inj ((f.edge.mp he).2.symm.trans xp))

private theorem Forest.cut {h : Heap α} (f : Forest h) {x p : Nat}
    (hx : x ∈ h.live) (xp : h.parent x = some p) : Forest (h.cut x p) := by
  refine ⟨?_, ?_, fun z => Subrelation.accessible (fun ez => ((f.cut_edge hx xp).mp ez).1)
    (f.acc z)⟩
  · intro q hq
    by_cases eq : q = p
    · subst q
      simpa only [Heap.cut, Function.update_self] using (f.nodup p hq).sublist List.erase_sublist
    · simpa [Heap.cut, eq] using f.nodup q hq
  · intro y q
    rw [f.cut_edge hx xp, f.edge]
    by_cases hy : y = x <;> simp [Heap.cut, hy]

private theorem Forest.attach {h : Heap α} (f : Forest h) {x y : Nat}
    (hx : x ∈ h.live) (hy : y ∈ h.live) (hxy : x ≠ y)
    (px : h.parent x = none) (py : h.parent y = none) : Forest (h.attach x y) := by
  have ex : ∀ {p}, ¬ Edge h x p := fun e => by simpa [px] using (f.edge.mp e).2
  have ey : ∀ {p}, ¬ Edge h y p := fun e => by simpa [py] using (f.edge.mp e).2
  have ee : ∀ {a b}, Edge (h.attach x y) a b ↔ Edge h a b ∨ (a = y ∧ b = x) := by
    intro a b
    by_cases hb : b = x <;> simp [Edge, Heap.attach, hx, hb, or_comm]
  have away {z : Nat} (hz : z ≠ x) : Acc (Edge (h.attach x y)) z := by
    refine acc_of_closed (P := (· ≠ x)) (fun {a b} e hb => ?_) (f.acc z) hz
    have old := (ee.mp e).resolve_right fun e => hb e.2
    exact ⟨old, by rintro rfl; exact ex old⟩
  refine ⟨?_, ?_, fun z => ⟨z, fun w hw => away ?_⟩⟩
  · intro z hz
    by_cases eq : z = x
    · subst z
      have : y ∉ h.children x := fun hm => ey ⟨hx, hm⟩
      simpa [Heap.attach, List.nodup_append, f.nodup x hx] using
        fun a ha (e : a = y) => this (e ▸ ha)
    · simpa [Heap.attach, eq] using f.nodup z hz
  · intro a b
    rw [ee, f.edge]
    by_cases ha : a = y <;> simp [Heap.attach, py, hy, eq_comm (a := x), ha]
  · rcases ee.mp hw with hw | ⟨rfl, _⟩
    · exact fun e => ex (e ▸ hw)
    · exact hxy.symm

private theorem Forest.meld [LinearOrder α] {h g : Heap α} (f : Forest h) (fg : Forest g)
    (sep : Disjoint h.live g.live) : Forest (h.meld g) := by
  have disj := Finset.disjoint_left.mp sep
  have ee : ∀ {a b}, Edge (h.meld g) a b ↔ Edge h a b ∨ Edge g a b := by
    intro a b
    by_cases hb : b ∈ h.live
    · simp [Edge, Heap.meld, hb, disj hb]
    · simp [Edge, Heap.meld, hb]
  refine ⟨?_, ?_, fun x => ⟨x, fun y hy => ?_⟩⟩
  · intro x hx
    by_cases hh : x ∈ h.live
    · simpa [Heap.meld, hh] using f.nodup x hh
    · simpa [Heap.meld, hh] using fg.nodup x (by simpa [Heap.meld, hh] using hx)
  · intro a b
    rw [ee, f.edge, fg.edge]
    by_cases ha : a ∈ h.live
    · simp [Heap.meld, ha, disj ha]
    · simp [Heap.meld, ha]
  · rcases ee.mp hy with hy | hy
    · refine acc_of_closed (P := (· ∈ h.live)) (fun e hb => ?_) (f.acc y) (f.edge.mp hy).1
      have old := (ee.mp e).resolve_right fun e => disj hb e.1
      exact ⟨old, (f.edge.mp old).1⟩
    · refine acc_of_closed (P := (· ∈ g.live)) (fun e hb => ?_) (fg.acc y) (fg.edge.mp hy).1
      have old := (ee.mp e).resolve_left fun e => disj e.1 hb
      exact ⟨old, (fg.edge.mp old).1⟩

-- Passing to a sublist can only move an entry to an earlier position.
private theorem index_sublist {l r : List Nat} (sub : l <+ r) (i : Nat) (hi : i < l.length) :
    ∃ j, ∃ hj : j < r.length, i ≤ j ∧ l[i] = r[j] := by
  induction sub generalizing i with
  | slnil => simp at hi
  | cons a _ ih =>
    obtain ⟨j, hj, hle, heq⟩ := ih i hi
    exact ⟨j + 1, by simpa using hj, by omega, heq⟩
  | cons_cons a _ ih =>
    cases i with
    | zero => exact ⟨0, by simp, Nat.le_refl _, rfl⟩
    | succ i =>
      obtain ⟨j, hj, hle, heq⟩ := ih i (by simpa using hi)
      exact ⟨j + 1, by simpa using hj, by omega, heq⟩

-- The unspent one-child-loss allowance is recorded in the unmarked case. During a cascade
-- only the current loss recipient may temporarily lack the inequality on its incoming edge.
private def loss (h : Heap α) (y : Nat) : Nat := if y ∈ h.marked then 1 else 0

private def Ordered (h : Heap α) (except : Option Nat := none) : Prop :=
  ∀ x ∈ h.live, ∀ (i : Nat) (hi : i < (h.children x).length),
    let y := (h.children x)[i]
    some y ≠ except → i ≤ h.rank y + loss h y

-- Order at one node depends only on its child list and the ranks and marks of its children.
private theorem Ordered.transfer {h g : Heap α} {p : Nat} (o : Ordered h) (hp : p ∈ h.live)
    (ch : g.children p = h.children p)
    (same : ∀ y ∈ h.children p, g.rank y = h.rank y ∧ loss g y = loss h y) :
    ∀ (i : Nat) (hi : i < (g.children p).length),
      i ≤ g.rank (g.children p)[i] + loss g (g.children p)[i] := by
  rw [ch]
  intro i hi
  rw [(same _ (List.getElem_mem hi)).1, (same _ (List.getElem_mem hi)).2]
  exact o p hp i hi (by simp)

private theorem Ordered.insert [LinearOrder α] {h : Heap α} {x : Nat} (k : α)
    (o : Ordered h) (f : Forest h) (fresh : x ∉ h.live) : Ordered (h.insert x k) := by
  intro p hp
  rcases Finset.mem_insert.mp hp with rfl | hp
  · simp [Heap.insert]
  · refine fun i hi _ => o.transfer hp ?_ (fun y hy => ?_) i hi
    · simp [Heap.insert, ne_of_mem_of_not_mem hp fresh]
    · exact ⟨by simp [rank, Heap.insert, ne_of_mem_of_not_mem (f.child_live hp hy) fresh], rfl⟩

private theorem Ordered.meld [LinearOrder α] {h g : Heap α} (o : Ordered h) (og : Ordered g)
    (f : Forest h) (fg : Forest g) (marks : h.marked ⊆ h.live) (marksg : g.marked ⊆ g.live)
    (sep : Disjoint h.live g.live) : Ordered (h.meld g) := by
  have disj := Finset.disjoint_left.mp sep
  refine fun p hp i hi _ => ?_
  by_cases hh : p ∈ h.live
  · refine o.transfer hh (by simp [Heap.meld, hh]) (fun y hy => ?_) i hi
    have hy := f.child_live hh hy
    simp [rank, loss, Heap.meld, hy, show y ∉ g.marked from fun hm => disj hy (marksg hm)]
  · have pg : p ∈ g.live := (Finset.mem_union.mp hp).resolve_left hh
    refine og.transfer pg (by simp [Heap.meld, hh]) (fun y hy => ?_) i hi
    have hn : y ∉ h.live := fun hn => disj hn (fg.child_live pg hy)
    simp [rank, loss, Heap.meld, hn, show y ∉ h.marked from fun hm => hn (marks hm)]

private theorem Ordered.attach {h : Heap α} (o : Ordered h) (f : Forest h) {x y : Nat}
    (hx : x ∈ h.live) (hxy : x ≠ y) (px : h.parent x = none) (py : h.parent y = none)
    (eq : h.rank x = h.rank y) : Ordered (h.attach x y) := by
  have same {p : Nat} (hp : p ∈ h.live) (z : Nat) (hz : z ∈ h.children p) :
      (h.attach x y).rank z = h.rank z ∧ loss (h.attach x y) z = loss h z := by
    have par := (f.edge.mp ⟨hp, hz⟩).2
    have nx : z ≠ x := fun e => by simp [e, px] at par
    have ny : z ≠ y := fun e => by simp [e, py] at par
    simp [rank, loss, Heap.attach, nx, ny]
  refine fun p hp i hi _ => ?_
  by_cases he : p = x
  · subst p
    simp only [Heap.attach, Function.update_self, List.length_append, List.length_singleton] at hi ⊢
    by_cases lt : i < (h.children x).length
    · obtain ⟨r, l⟩ := same hx _ (List.getElem_mem lt)
      rw [List.getElem_append_left lt]
      exact (o x hx i lt (by simp)).trans_eq (congrArg₂ _ r.symm l.symm)
    · have hix : i = (h.children x).length := by omega
      subst i
      simpa [List.getElem_append_right, rank, loss, hxy.symm] using eq.le
  · exact o.transfer hp (by simp [Heap.attach, he]) (same hp) i hi

private def Owes (h : Heap α) (x : Nat) : Prop :=
  ∀ p ∈ h.live, ∀ (i : Nat) (hi : i < (h.children p).length),
    (h.children p)[i] = x → i ≤ h.rank x + loss h x + 1

private theorem Ordered.cut {h : Heap α} (f : Forest h) {x p : Nat} {exc : Option Nat}
    (o : Ordered h exc) (hx : x ∈ h.live) (xp : h.parent x = some p)
    (he : exc = none ∨ exc = some x) : Ordered (h.cut x p) (some p) ∧ Owes (h.cut x p) p := by
  have ep := f.edge.mpr ⟨hx, xp⟩
  have ch (q : Nat) : (h.cut x p).children q <+ h.children q := by
    by_cases e : q = p
    · simpa [Heap.cut, e] using List.erase_sublist
    · simp [Heap.cut, e]
  have bound (q : Nat) (hq : q ∈ (h.cut x p).live) (i : Nat)
      (hi : i < ((h.cut x p).children q).length) :
      let y := ((h.cut x p).children q)[i]
      i ≤ h.rank y + loss (h.cut x p) y := by
    have los {y : Nat} (ny : y ≠ x) : loss (h.cut x p) y = loss h y := by
      simp [loss, Heap.cut, ny]
    have ny := ((f.cut_edge hx xp).mp ⟨hq, List.getElem_mem hi⟩).2
    obtain ⟨j, hj, hjge, same⟩ := index_sublist (ch q) i hi
    have old := o q hq j hj (by rw [← same]; rcases he with rfl | rfl <;> simp [ny])
    rw [← same] at old
    exact (hjge.trans old).trans_eq (congrArg _ (los ny).symm)
  refine ⟨fun q hq i hi hne => ?_, fun q hq i hi eq => ?_⟩
  · have neq : ((h.cut x p).children q)[i] ≠ p := fun e => hne (congrArg some e)
    have r {y : Nat} (ny : y ≠ p) : (h.cut x p).rank y = h.rank y := by
      simp [rank, Heap.cut, ny]
    exact (bound q hq i hi).trans_eq (congrArg (· + _) (r neq).symm)
  · have b := bound q hq i hi
    have r : (h.cut x p).rank p + 1 = h.rank p := by
      have := List.length_pos_of_mem ep.2
      simp only [rank, Heap.cut, Function.update_self, List.length_erase_of_mem ep.2]
      omega
    simp only [eq] at b
    omega

private structure Shape (h : Heap α) (exc : Option Nat := none) : Prop where
  forest : Forest h
  order : Ordered h exc
  marks : ∀ ⦃x⦄, x ∈ h.marked → x ∈ h.live ∧ h.parent x ≠ none

private theorem Shape.cut {h : Heap α} {x p : Nat} {exc : Option Nat}
    (s : Shape h exc) (hx : x ∈ h.live) (hp : h.parent x = some p)
    (he : exc = none ∨ exc = some x) : Shape (h.cut x p) (some p) ∧ Owes (h.cut x p) p := by
  obtain ⟨ordered, owes⟩ := s.order.cut s.forest hx hp he
  refine ⟨⟨s.forest.cut hx hp, ordered, ?_⟩, owes⟩
  intro y hy
  obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hy
  simpa [Heap.cut, hne] using s.marks hm

private def Frontier (h : Heap α) (rs : List Nat) : Prop :=
  rs.Nodup ∧ ∀ x, x ∈ rs ↔ x ∈ h.live ∧ h.parent x = none

private theorem Frontier.perm {h : Heap α} {rs ts : List Nat} (f : Frontier h rs)
    (p : rs.Perm ts) : Frontier h ts :=
  ⟨p.nodup_iff.mp f.1, fun x => (p.mem_iff (a := x)).symm.trans (f.2 x)⟩

private theorem Frontier.cut {h : Heap α} {x p : Nat} (f : Frontier h h.roots)
    (hx : x ∈ h.live) (hp : h.parent x = some p) : Frontier (h.cut x p) (x :: h.roots) := by
  have notRoot : x ∉ h.roots := fun hr => by simpa [hp] using (f.2 x).mp hr
  refine ⟨List.nodup_cons.mpr ⟨notRoot, f.1⟩, fun y => ?_⟩
  by_cases e : y = x
  · subst y
    simp [Heap.cut, hx]
  · simp [Heap.cut, e, f.2]

private theorem Shape.cascade {h : Heap α} {x : Nat} (s : Shape h (some x)) (owe : Owes h x)
    (f : Frontier h h.roots) (hx : x ∈ h.live) :
    let g := (h.cascade x).1
    Shape g ∧ Frontier g g.roots ∧ g.live = h.live ∧ g.key = h.key ∧ g.minimum = h.minimum ∧
      h.roots ⊆ g.roots ∧ ∀ ⦃y q⦄, Edge g y q → Edge h y q := by
  rw [Heap.cascade]
  split
  · rename_i px
    refine ⟨⟨s.forest, fun p hp i hi _ => s.order p hp i hi fun he => ?_, s.marks⟩, f, rfl, rfl,
      rfl, List.Subset.refl _, fun _ _ e => e⟩
    have par := (s.forest.edge.mp ⟨hp, List.getElem_mem hi⟩).2
    simp [Option.some.inj he, px] at par
  · rename_i p px
    split
    · obtain ⟨shape, nextOwe⟩ := s.cut hx px (Or.inr rfl)
      obtain ⟨sg, fg, live, key, min, roots, edges⟩ :=
        shape.cascade nextOwe (f.cut hx px) (s.forest.edge.mpr ⟨hx, px⟩).1
      exact ⟨sg, fg, live, key, min, List.Subset.trans (List.subset_cons_self ..) roots,
        fun _ _ e => ((s.forest.cut_edge hx px).mp (edges e)).1⟩
    · rename_i hm
      refine ⟨⟨⟨s.forest.nodup, s.forest.edge, s.forest.acc⟩, fun q hq i hi _ => ?_, ?_⟩, f, rfl,
        rfl, rfl, List.Subset.refl _, fun _ _ e => e⟩
      · by_cases e : (h.children q)[i] = x
        · simpa [e, loss, hm, rank] using owe q hq i hi e
        · simpa [loss, e, rank] using s.order q hq i hi (by simp [e])
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact ⟨hx, by simp [px]⟩
        · exact s.marks hy
termination_by h.marked.card
decreasing_by exact Finset.card_erase_lt_of_mem ‹x ∈ h.marked›

private theorem cheaper_mem [LinearOrder α] {key : Nat → α} {rs : List Nat} {a b : Option Nat}
    (ha : ∀ x ∈ a, x ∈ rs) (hb : ∀ x ∈ b, x ∈ rs) : ∀ x ∈ cheaper key a b, x ∈ rs := by
  cases a <;> cases b <;> simp_all [cheaper]
  split <;> simp_all

private theorem cheaper_none [LinearOrder α] {key : Nat → α} {a b : Option Nat} :
    cheaper key a b = none ↔ a = none ∧ b = none := by
  cases a <;> cases b <;> simp [cheaper]
  split <;> simp

private theorem Forest.reaches_root {h : Heap α} (f : Forest h) {x : Nat} (hx : x ∈ h.live) :
    ∃ r ∈ h.live, h.parent r = none ∧ Relation.ReflTransGen (Edge h) x r := by
  classical
  let ancestors (y : Nat) := h.live.filter fun z => Relation.ReflTransGen (Edge h) y z
  suffices ∀ k : Nat, ∀ y ∈ h.live, (ancestors y).card = k →
      ∃ r ∈ h.live, h.parent r = none ∧ Relation.ReflTransGen (Edge h) y r by
    exact this _ x hx rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro y hy card
    cases hp : h.parent y with
    | none => exact ⟨y, hy, hp, .refl⟩
    | some p =>
      have ep := f.edge.mpr ⟨hy, hp⟩
      have lt : (ancestors p).card < (ancestors y).card := by
        apply Finset.card_lt_card
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨?_, ?_⟩
        · intro z hz
          obtain ⟨hz, path⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨hz, path.head ep⟩
        · intro eq
          have hy' : y ∈ ancestors y := Finset.mem_filter.mpr ⟨hy, .refl⟩
          have path := (Finset.mem_filter.mp (eq ▸ hy' : y ∈ ancestors p)).2
          exact f.wf.transGen.irrefl.irrefl y (Relation.TransGen.head' ep path)
      obtain ⟨r, hr, par, path⟩ := ih _ (lt.trans_eq card) p ep.1 rfl
      exact ⟨r, hr, par, path.head ep⟩

private def HeapOrder [LE α] (h : Heap α) : Prop :=
  ∀ ⦃y x⦄, Edge h y x → h.key x ≤ h.key y

private theorem cheaper_le [LinearOrder α] {key : Nat → α} {a b : Option Nat} {x z : Nat}
    (hz : z ∈ cheaper key a b) (hx : x ∈ a ∨ x ∈ b) : key z ≤ key x := by
  cases a <;> cases b <;> grind [cheaper]

private structure Valid [LE α] (h : Heap α) : Prop where
  shape : Shape h
  roots : Frontier h h.roots
  cached : ∀ x ∈ h.minimum, x ∈ h.roots
  noMin : h.minimum = none → h.roots = []
  keys : HeapOrder h
  minKey : ∀ z ∈ h.minimum, ∀ y ∈ h.live, h.key z ≤ h.key y

private theorem Valid.empty [LE α] (dummy : α) : Valid (Heap.empty dummy) := by
  refine ⟨⟨Forest.empty dummy, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
    simp [Heap.empty, Ordered, HeapOrder, Edge]

private theorem Valid.min_some [LE α] {h : Heap α} (v : Valid h) {x : Nat} (hx : x ∈ h.live) :
    ∃ r, h.minimum = some r ∧ r ∈ h.live ∧ h.parent r = none ∧ h.key r ≤ h.key x := by
  obtain ⟨r, hr, par, _⟩ := v.shape.forest.reaches_root hx
  have e := (v.roots.2 r).mpr ⟨hr, par⟩
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp fun he => by simp [v.noMin he] at e
  obtain ⟨live, root⟩ := (v.roots.2 m).mp (v.cached m hm)
  exact ⟨m, hm, live, root, v.minKey m hm x hx⟩

private theorem Valid.insert [LinearOrder α] {h : Heap α} {x : Nat} (v : Valid h)
    (k : α) (fresh : x ∉ h.live) : Valid (h.insert x k) := by
  have keep {y : Nat} (hy : y ∈ h.live) : (h.insert x k).key y = h.key y := by
    simp [Heap.insert, ne_of_mem_of_not_mem hy fresh]
  refine ⟨⟨v.shape.forest.insert k fresh, v.shape.order.insert k v.shape.forest fresh, ?_⟩,
    ⟨List.nodup_cons.mpr ⟨fun hm => fresh ((v.roots.2 x).mp hm).1, v.roots.1⟩, ?_⟩,
    cheaper_mem (fun y hy => List.mem_cons_of_mem _ (v.cached y hy)) (by simp [Heap.insert]),
    by simp [Heap.insert, cheaper_none], ?_, ?_⟩
  · intro y hy
    have old := v.shape.marks hy
    simpa [Heap.insert, ne_of_mem_of_not_mem old.1 fresh] using old
  · intro y
    by_cases e : y = x <;> simp [Heap.insert, e, v.roots.2]
  · intro y p he
    have pNe : p ≠ x := by
      rintro rfl
      simp [Edge, Heap.insert] at he
    have old : Edge h y p := by simpa [Edge, Heap.insert, pNe] using he
    rw [keep old.1, keep (v.shape.forest.edge.mp old).1]
    exact v.keys old
  · intro z hz y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact cheaper_le hz (Or.inr (by simp))
    · obtain ⟨r, hr, live, _, le⟩ := v.min_some hy
      apply (cheaper_le hz (Or.inl hr)).trans
      change (h.insert x k).key r ≤ _
      rwa [keep live, keep hy]

private theorem Valid.meld [LinearOrder α] {h g : Heap α} (v : Valid h) (vg : Valid g)
    (sep : Disjoint h.live g.live) : Valid (h.meld g) := by
  have disj := Finset.disjoint_left.mp sep
  have leftKey {x : Nat} (hx : x ∈ h.live) : (h.meld g).key x = h.key x := by simp [Heap.meld, hx]
  have rightKey {x : Nat} (hx : x ∈ g.live) : (h.meld g).key x = g.key x := by
    simp [Heap.meld, show x ∉ h.live from fun hh => disj hh hx]
  refine ⟨⟨v.shape.forest.meld vg.shape.forest sep,
    v.shape.order.meld vg.shape.order v.shape.forest vg.shape.forest
      (fun _ hx => (v.shape.marks hx).1) (fun _ hx => (vg.shape.marks hx).1) sep, ?_⟩,
    ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · have hx' := v.shape.marks hx
      simp [Heap.meld, hx'.1, hx'.2]
    · have hx' := vg.shape.marks hx
      simp [Heap.meld, hx'.1, hx'.2, show x ∉ h.live from fun hm => disj hm hx'.1]
  · exact List.nodup_append.mpr ⟨v.roots.1, vg.roots.1, fun x hx y hy e =>
      disj ((v.roots.2 x).mp hx).1 (e ▸ ((vg.roots.2 y).mp hy).1)⟩
  · intro x
    by_cases hx : x ∈ h.live
    · simp [Heap.meld, v.roots.2, vg.roots.2, hx, disj hx]
    · simp [Heap.meld, v.roots.2, vg.roots.2, hx]
  · exact cheaper_mem (fun y hy => List.mem_append_left _ (v.cached y hy))
      (fun y hy => List.mem_append_right _ (vg.cached y hy))
  · intro he
    obtain ⟨hh, hg⟩ := cheaper_none.mp he
    simp [Heap.meld, v.noMin hh, vg.noMin hg]
  · intro y x he
    by_cases hx : x ∈ h.live
    · have old : Edge h y x := ⟨hx, by simpa [Heap.meld, hx] using he.2⟩
      rw [leftKey hx, leftKey (v.shape.forest.edge.mp old).1]
      exact v.keys old
    · have old : Edge g y x := ⟨(Finset.mem_union.mp he.1).resolve_left hx, by
        simpa [Heap.meld, hx] using he.2⟩
      rw [rightKey old.1, rightKey (vg.shape.forest.edge.mp old).1]
      exact vg.keys old
  · intro z hz y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨r, hr, live, _, le⟩ := v.min_some hy
      refine (cheaper_le hz (Or.inl hr)).trans (?_ : (h.meld g).key r ≤ _)
      rwa [leftKey live, leftKey hy]
    · obtain ⟨r, hr, live, _, le⟩ := vg.min_some hy
      refine (cheaper_le hz (Or.inr hr)).trans (?_ : (h.meld g).key r ≤ _)
      rwa [rightKey live, rightKey hy]

private theorem Valid.decrease [LinearOrder α] {h : Heap α} (v : Valid h) {x : Nat}
    (hx : x ∈ h.live) (k : α) (lower : k ≤ h.key x) :
    Valid (h.decrease x k).1 ∧ (h.decrease x k).1.live = h.live := by
  let key' := Function.update h.key x k
  let a : Heap α := { h with key := key', minimum := cheaper key' h.minimum (some x) }
  have sa : Shape a := ⟨⟨v.shape.forest.nodup, v.shape.forest.edge, v.shape.forest.acc⟩,
    v.shape.order, v.shape.marks⟩
  have ma : a.minimum ≠ none := by simp [a, cheaper_none]
  have keyLe (y : Nat) : a.key y ≤ h.key y := by
    by_cases e : y = x <;> simp [a, key', e, lower]
  have keyEq {y : Nat} (e : y ≠ x) : a.key y = h.key y := by simp [a, key', e]
  have keysA {y q : Nat} (edge : Edge h y q) (ok : y = x → h.key q ≤ k) : a.key q ≤ a.key y := by
    refine (keyLe q).trans ?_
    by_cases ye : y = x
    · subst y
      simpa [a, key'] using ok rfl
    · exact (v.keys edge).trans_eq (keyEq ye).symm
  have minA : ∀ z ∈ a.minimum, ∀ y ∈ a.live, a.key z ≤ a.key y := by
    intro z hz y hy
    by_cases e : y = x
    · exact cheaper_le hz (Or.inr (by simp [e]))
    · obtain ⟨r, hr, _, _, le⟩ := v.min_some hy
      exact (cheaper_le hz (Or.inl hr)).trans ((keyLe r).trans (le.trans_eq (keyEq e).symm))
  unfold Heap.decrease
  dsimp only
  split
  · rename_i hp
    refine ⟨⟨sa, v.roots, cheaper_mem v.cached (by simpa using (v.roots.2 x).mpr ⟨hx, hp⟩),
      fun e => (ma e).elim, fun y q edge => keysA edge fun eq => ?_, minA⟩, rfl⟩
    have par := (v.shape.forest.edge.mp edge).2
    simp [eq, hp] at par
  · rename_i p hp
    have ph := (sa.forest.edge.mpr ⟨hx, hp⟩).1
    split
    · obtain ⟨s, owe⟩ := sa.cut hx hp (Or.inl rfl)
      obtain ⟨sg, fg, pl, pk, pm, roots, pe⟩ :=
        s.cascade owe (Frontier.cut (h := a) v.roots hx hp) ph
      refine ⟨⟨sg, fg, ?_, fun e => (ma (pm ▸ e)).elim, fun y q edge => ?_, ?_⟩, pl⟩
      · rw [pm]
        exact cheaper_mem (fun y hy => roots (List.mem_cons_of_mem _ (v.cached y hy)))
          fun y hy => roots (by simp [Option.mem_some.mp hy, Heap.cut])
      · obtain ⟨old, ny⟩ := (sa.forest.cut_edge hx hp).mp (pe edge)
        rw [pk]
        exact keysA old (fun e => (ny e).elim)
      · rw [pm, pl, pk]
        exact minA
    · rename_i ge
      refine ⟨⟨sa, v.roots, fun y hy => ?_, fun e => (ma e).elim, fun y q edge =>
        keysA edge fun eq => ?_, minA⟩, rfl⟩
      · obtain ⟨z, hz, _, par, le⟩ := v.min_some ph
        have ne : z ≠ x := fun e => by simp [e, hp] at par
        have eq : a.minimum = some z := by
          simp only [a, hz, cheaper]
          exact ite_eq_right fun less => ge (lt_of_lt_of_le (by simpa [key', ne] using less) le)
        rw [eq, ← hz] at hy
        exact v.cached y hy
      · have par := (v.shape.forest.edge.mp edge).2
        rw [eq, hp] at par
        rw [← Option.some.inj par]
        exact le_of_not_gt ge

private def promote (h : Heap α) (y : Nat) : Heap α :=
  { h with parent := Function.update h.parent y none, marked := h.marked.erase y }

private def removeRoot (h : Heap α) (x : Nat) : Heap α :=
  (h.children x).foldl promote { h with
    live := h.live.erase x
    children := Function.update h.children x []
    roots := []
    minimum := none }

private theorem promote_fields (h : Heap α) (cs : List Nat) :
    let g := cs.foldl promote h
    g.live = h.live ∧ g.key = h.key ∧ g.children = h.children ∧
      (∀ y, g.parent y = if y ∈ cs then none else h.parent y) ∧
      (∀ y, y ∈ g.marked ↔ y ∈ h.marked ∧ y ∉ cs) := by
  induction cs generalizing h with
  | nil => simp
  | cons a cs ih =>
    obtain ⟨hl, hk, hc, hp, hm⟩ := ih (promote h a)
    refine ⟨hl, hk, hc, ?_, ?_⟩
    · intro y
      rw [List.foldl_cons, hp]
      by_cases e : y = a <;> by_cases he : y ∈ cs <;> simp [promote, e, he]
    · intro y
      rw [List.foldl_cons, hm]
      simp only [promote, Finset.mem_erase, List.mem_cons]
      tauto

private theorem removeRoot_fields (h : Heap α) (x : Nat) :
    let g := removeRoot h x
    g.live = h.live.erase x ∧ g.key = h.key ∧ g.children = Function.update h.children x [] ∧
      (∀ y, g.parent y = if y ∈ h.children x then none else h.parent y) ∧
      (∀ y, y ∈ g.marked ↔ y ∈ h.marked ∧ y ∉ h.children x) :=
  promote_fields _ (h.children x)

private theorem removeRoot_valid [LE α] {h : Heap α} (v : Valid h) {x : Nat} (xr : x ∈ h.roots) :
    let g := removeRoot h x
    Shape g ∧ HeapOrder g ∧ Frontier g (h.children x ++ h.roots.erase x) := by
  let g := removeRoot h x
  obtain ⟨live, key, children, parent, marked⟩ := removeRoot_fields h x
  have ⟨xl, xp⟩ := (v.roots.2 x).mp xr
  have par {a b : Nat} (hb : b ∈ h.live) (ha : a ∈ h.children b) : h.parent a = some b :=
    (v.shape.forest.edge.mp ⟨hb, ha⟩).2
  have rootNotChild {y : Nat} (hy : y ∈ h.roots) : y ∉ h.children x := by
    intro he
    simpa [((v.roots.2 y).mp hy).2] using par xl he
  have edgeEq {a b : Nat} : Edge g a b ↔ Edge h a b ∧ b ≠ x := by
    change b ∈ g.live ∧ a ∈ g.children b ↔ _
    rw [live, children]
    by_cases e : b = x <;> simp [Edge, e]
  refine ⟨⟨⟨?_, ?_, fun z => Subrelation.accessible (fun e => (edgeEq.mp e).1)
    (v.shape.forest.acc z)⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a ha
    rw [live] at ha
    rw [children, Function.update_of_ne (Finset.mem_erase.mp ha).1]
    exact v.shape.forest.nodup a (Finset.mem_erase.mp ha).2
  · intro a b
    rw [edgeEq, v.shape.forest.edge, live, parent]
    by_cases he : a ∈ h.children x
    · simp [he, par xl he, and_assoc, eq_comm]
    · by_cases ae : a = x
      · simp [ae, xp]
      · have : a ∈ h.live → h.parent a = some b → b ≠ x := by
          rintro ha eq rfl
          exact he (v.shape.forest.edge.mpr ⟨ha, eq⟩).2
        simp only [he, ite_false, Finset.mem_erase]
        tauto
  · refine fun b hb i hi _ => ?_
    have ⟨bnx, bl⟩ := Finset.mem_erase.mp (live ▸ hb)
    refine v.shape.order.transfer bl (by rw [children, Function.update_of_ne bnx])
      (fun y hy => ?_) i hi
    have anx : y ≠ x := fun e => by simpa [e, xp] using par bl hy
    have anc : y ∉ h.children x := fun hm =>
      bnx (Option.some.inj ((par bl hy).symm.trans (par xl hm)))
    exact ⟨by simp [rank, children, anx], by simp [loss, marked, anc]⟩
  · intro a ha
    obtain ⟨old, anc⟩ := (marked a).mp ha
    have old := v.shape.marks old
    rw [live, parent]
    exact ⟨Finset.mem_erase.mpr ⟨fun e => old.2 (e ▸ xp), old.1⟩, by simpa [anc] using old.2⟩
  · intro a b e
    rw [key]
    exact v.keys (edgeEq.mp e).1
  · exact List.nodup_append.mpr ⟨v.shape.forest.nodup x xl, v.roots.1.sublist List.erase_sublist,
      fun a ha b hb eq => rootNotChild (List.erase_subset hb) (eq ▸ ha)⟩
  · intro a
    rw [List.mem_append, List.Nodup.mem_erase_iff v.roots.1, v.roots.2, live, Finset.mem_erase,
      parent]
    by_cases hc : a ∈ h.children x
    · simp [hc, v.shape.forest.child_live xl hc, show a ≠ x from fun e => rootNotChild xr (e ▸ hc)]
    · simp [hc, and_assoc]

open Relation

private theorem Forest.parent_unique {h : Heap α} (f : Forest h) {a b c : Nat}
    (ab : Edge h a b) (ac : Edge h a c) : b = c :=
  Option.some.inj ((f.edge.mp ab).2.symm.trans (f.edge.mp ac).2)

private theorem sibling_path {h : Heap α} (f : Forest h) {a b x : Nat}
    (ax : Edge h a x) (bx : Edge h b x) (ab : ReflTransGen (Edge h) a b) : a = b := by
  rcases ab.cases_head with eq | ⟨y, ay, yb⟩
  · exact eq
  · have eq := f.parent_unique ax ay
    subst y
    exact (f.wf.transGen.irrefl.irrefl x (TransGen.tail' yb bx)).elim

-- We construct the view by well-founded recursion on child edges. Unique parents and
-- acyclicity then rule out shared addresses, both between siblings and at the root.
private theorem Forest.view {h : Heap α} (f : Forest h) {x : Nat} (hx : x ∈ h.live) :
    ∃ t : FibonacciTree Nat, h.View t ∧ t.root = x ∧ t.elements.Nodup ∧
      ∀ y ∈ t.elements, y ∈ h.live ∧ ReflTransGen (Edge h) y x := by
  classical
  induction f.acc x with
  | intro x _ ih =>
    have trees (y : Nat) (hy : y ∈ h.children x) := ih y ⟨hx, hy⟩ (f.child_live hx hy)
    choose t ht hr hn hm using trees
    let cs := (h.children x).attach.map fun y => t y.1 y.2
    have fields : cs.map FibonacciTree.root = h.children x := by
      simp [cs, List.map_map, Function.comp_def, hr]
    have below : ∀ c ∈ cs, h.View c := by
      intro c hc
      obtain ⟨⟨y, hy⟩, _, rfl⟩ := List.mem_map.mp hc
      exact ht y hy
    have props {c : FibonacciTree Nat} (hc : c ∈ cs) :
        Edge h c.root x ∧ c.elements.Nodup ∧ ∀ y ∈ c.elements,
          y ∈ h.live ∧ ReflTransGen (Edge h) y c.root := by
      obtain ⟨⟨y, hy⟩, _, rfl⟩ := List.mem_map.mp hc
      simp only [hr]
      exact ⟨⟨hx, hy⟩, hn y hy, hm y hy⟩
    have sep : cs.Pairwise (fun c d => Disjoint c.elements d.elements) := by
      have pd : cs.Pairwise (fun c d => c.root ≠ d.root) := by
        rw [← List.pairwise_map]
        exact fields ▸ f.nodup x hx
      apply pd.imp_of_mem
      intro c d hc hd ne
      apply Multiset.disjoint_left.mpr
      intro y hy hy'
      have pc := props hc
      have pd := props hd
      have unique : Relator.RightUnique (Edge h) := @Forest.parent_unique _ _ f
      rcases ReflTransGen.total_of_right_unique unique (pc.2.2 y hy).2 (pd.2.2 y hy').2 with
        hcd | hdc
      · exact ne (sibling_path f pc.1 pd.1 hcd)
      · exact ne (sibling_path f pd.1 pc.1 hdc).symm
    have childElements : (cs.map FibonacciTree.elements).sum =
        (cs : Multiset (FibonacciTree Nat)).bind FibonacciTree.elements := rfl
    refine ⟨.node cs.length x cs, .node fields below, rfl, ?_, ?_⟩
    · rw [FibonacciTree.elements, Multiset.nodup_cons, childElements]
      refine ⟨?_, Multiset.nodup_bind.mpr ⟨fun c hc => (props hc).2.1, ⟨cs, rfl, sep⟩⟩⟩
      intro hx'
      obtain ⟨c, hc, hr⟩ := Multiset.mem_bind.mp hx'
      have pc := props hc
      exact f.wf.transGen.irrefl.irrefl x (TransGen.tail' (pc.2.2 x hr).2 pc.1)
    · intro y hy
      rw [FibonacciTree.elements, Multiset.mem_cons, childElements] at hy
      rcases hy with eq | hy
      · subst y
        exact ⟨hx, .refl⟩
      · obtain ⟨c, hc, hy⟩ := Multiset.mem_bind.mp hy
        obtain ⟨live, path⟩ := (props hc).2.2 y hy
        exact ⟨live, path.tail (props hc).1⟩

private theorem loss_le_one (h : Heap α) (x : Nat) : loss h x ≤ 1 := by
  unfold loss
  split <;> omega

private theorem Shape.subtree {h : Heap α} (s : Shape h) {x : Nat} (hx : x ∈ h.live) :
    ∃ t : FibonacciTree Nat, h.View t ∧ t.root = x ∧ t.elements.Nodup ∧
      (∀ y ∈ t.elements, y ∈ h.live) ∧ Nat.fib (h.rank x + 2) ≤ t.elements.card := by
  obtain ⟨t, v, eq, nd, live⟩ := s.forest.view hx
  refine ⟨t, v, eq, nd, fun y hy => (live y hy).1, ?_⟩
  rw [← eq]
  apply v.fib_le_card
  intro y hy i hi
  have ord := s.order y (live y hy).1 i hi (by simp)
  have small := loss_le_one h (h.children y)[i]
  omega

private theorem Shape.fib_bound {h : Heap α} (s : Shape h) {x : Nat} (hx : x ∈ h.live) :
    Nat.fib (h.rank x + 2) ≤ h.live.card := by
  obtain ⟨t, _, _, nd, live, fib⟩ := s.subtree hx
  apply fib.trans
  rw [← Multiset.toFinset_card_of_nodup nd]
  exact Finset.card_le_card fun y hy => live y (Multiset.mem_toFinset.mp hy)

private theorem golden_pow_le_fib (k : Nat) : Real.goldenRatio ^ k ≤ (Nat.fib (k + 2) : ℝ) := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num
  | one =>
    rw [show Nat.fib (1 + 2) = 2 by decide]
    simpa using Real.goldenRatio_lt_two.le
  | more k h₀ h₁ =>
    rw [Nat.fib_add_two (n := k + 2), Nat.cast_add]
    have eq := Real.goldenRatio_pow_sub_goldenRatio_pow k
    linarith

private theorem Shape.rank_le_log {h : Heap α} (s : Shape h) {x : Nat} (hx : x ∈ h.live) :
    h.rank x ≤ 2 * h.live.card.log2 + 1 := by
  have nonzero : h.live.card ≠ 0 := (Finset.card_pos.mpr ⟨x, hx⟩).ne'
  have squared : (2 : ℝ) ≤ Real.goldenRatio ^ 2 := by
    rw [Real.goldenRatio_sq]
    linarith [Real.one_lt_goldenRatio]
  have powle : (2 : ℝ) ^ (h.rank x / 2) ≤ (h.live.card : ℝ) := calc
    _ ≤ (Real.goldenRatio ^ 2) ^ (h.rank x / 2) := by gcongr
    _ = Real.goldenRatio ^ (2 * (h.rank x / 2)) := (pow_mul ..).symm
    _ ≤ Real.goldenRatio ^ h.rank x := pow_le_pow_right₀ Real.one_lt_goldenRatio.le (by omega)
    _ ≤ (Nat.fib (h.rank x + 2) : ℝ) := golden_pow_le_fib _
    _ ≤ (h.live.card : ℝ) := by exact_mod_cast s.fib_bound hx
  have d : h.rank x / 2 ≤ h.live.card.log2 := (Nat.le_log2 nonzero).mpr (by exact_mod_cast powle)
  omega

-- The physical root list is empty while consolidating. `Frontier` instead tracks the
-- pending handles and occupied bins, so two collision candidates are always distinct roots.
private structure WorkForest [LE α] (h : Heap α) : Prop where
  shape : Shape h
  order : HeapOrder h

private structure Frame (h s : Heap α) (changed : List Nat) : Prop where
  live : s.live = h.live
  key : s.key = h.key
  marks : s.marked ⊆ h.marked
  rank : ∀ z, z ∉ changed → s.rank z = h.rank z

private theorem Frame.refl (h : Heap α) (changed : List Nat) : Frame h h changed :=
  ⟨rfl, rfl, fun _ p => p, fun _ _ => rfl⟩

private theorem Frame.trans {h s t : Heap α} {ls ms ns : List Nat} (a : Frame h s ls)
    (b : Frame s t ms) (l : ls ⊆ ns) (m : ms ⊆ ns) : Frame h t ns :=
  ⟨b.live.trans a.live, b.key.trans a.key, fun _ hx => a.marks (b.marks hx),
    fun z hz => (b.rank z (fun h => hz (m h))).trans (a.rank z (fun h => hz (l h)))⟩

private theorem attach_spec [LinearOrder α] {h : Heap α} {x y : Nat} {rs : List Nat}
    (s : WorkForest h) (f : Frontier h (x :: y :: rs))
    (eq : h.rank y = h.rank x) (le : h.key x ≤ h.key y) :
    WorkForest (h.attach x y) ∧ Frontier (h.attach x y) (x :: rs) ∧
      Frame h (h.attach x y) [x, y] ∧ (h.attach x y).rank x = h.rank x + 1 := by
  have ⟨hx, px⟩ := (f.2 x).mp (by simp)
  have ⟨hy, py⟩ := (f.2 y).mp (by simp)
  have nd := f.1
  simp only [List.nodup_cons, List.mem_cons, not_or] at nd
  obtain ⟨⟨hxy, nx⟩, ny, nrs⟩ := nd
  have out : Forest (h.attach x y) := s.shape.forest.attach hx hy hxy px py
  refine ⟨⟨⟨out, s.shape.order.attach s.shape.forest hx hxy px py eq.symm, fun z hz => ?_⟩,
    fun a b ed => ?_⟩, ⟨List.nodup_cons.mpr ⟨nx, nrs⟩, fun z => ?_⟩,
    ⟨rfl, rfl, Finset.erase_subset _ _, fun z hz => ?_⟩, by simp [rank, Heap.attach]⟩
  · obtain ⟨ze, zm⟩ := Finset.mem_erase.mp hz
    simpa [Heap.attach, ze] using s.shape.marks zm
  · obtain ⟨al, pa⟩ := out.edge.mp ed
    by_cases ae : a = y
    · subst a
      have eq : x = b := by simpa [Heap.attach] using pa
      exact eq ▸ le
    · exact s.order (s.shape.forest.edge.mpr ⟨al, by simpa [Heap.attach, ae] using pa⟩)
  · by_cases ze : z = y
    · simp [Heap.attach, ze, Ne.symm hxy, ny]
    · simpa [Heap.attach, ze] using f.2 z
  · simp only [List.mem_cons, not_or] at hz
    simp [rank, Heap.attach, hz.1]

private theorem link_spec [LinearOrder α] {h : Heap α} {x y : Nat} {rs : List Nat}
    (s : WorkForest h) (f : Frontier h (x :: y :: rs)) (eq : h.rank x = h.rank y) :
    let r := h.link x y
    WorkForest r.1 ∧ Frontier r.1 (r.2 :: rs) ∧ Frame h r.1 [x, y] ∧
      r.1.rank r.2 = h.rank x + 1 ∧ (r.2 = x ∨ r.2 = y) := by
  by_cases he : h.key x ≤ h.key y
  · simp only [Heap.link, ite_eq_left he]
    obtain ⟨ws, fs, fr, rk⟩ := attach_spec s f eq.symm he
    exact ⟨ws, fs, fr, rk, Or.inl trivial⟩
  · simp only [Heap.link, ite_eq_right he]
    obtain ⟨ws, fs, fr, rk⟩ := attach_spec s (f.perm (List.Perm.swap ..)) eq (le_of_not_ge he)
    exact ⟨ws, fs, ⟨fr.live, fr.key, fr.marks, fun z nz => fr.rank z (by simpa [or_comm] using nz)⟩,
      rk.trans (congrArg (· + 1) eq.symm), Or.inr trivial⟩

-- The first bin is for rank `d`. Even an empty bin advances the rank for the tail.
private def Fits (h : Heap α) : Nat → List (Option Nat) → Prop
  | _, [] => True
  | d, b :: bs => (∀ y ∈ b, h.rank y = d) ∧ Fits h (d + 1) bs

private theorem Fits.frame {h g : Heap α} {d : Nat} {bins : List (Option Nat)} {ls : List Nat}
    (f : Fits h d bins) (fr : Frame h g ls)
    (sep : ∀ z ∈ bins.filterMap id, z ∉ ls) : Fits g d bins := by
  induction bins generalizing d with
  | nil => trivial
  | cons b bs ih =>
    refine ⟨fun y hy => ?_, ih f.2 fun z hz => sep z ?_⟩
    · rw [fr.rank y (sep y (List.mem_filterMap.mpr ⟨b, by simp, hy⟩)), f.1 y hy]
    · cases b <;> simp_all

private theorem fits_append {h : Heap α} {d : Nat} {xs ys : List (Option Nat)} :
    Fits h d (xs ++ ys) ↔ Fits h d xs ∧ Fits h (d + xs.length) ys := by
  induction xs generalizing d with
  | nil => simp [Fits]
  | cons x xs ih => simp [Fits, ih, and_assoc, Nat.add_assoc, Nat.add_comm 1]

private theorem fits_replicate_none (h : Heap α) (d k : Nat) :
    Fits h d (List.replicate k none) := by
  induction k generalizing d <;> simp_all [Fits, List.replicate_succ]

private theorem rankBound {h : Heap α} (s : Shape h) {R z : Nat} (hz : z ∈ h.live)
    (bound : 2 * h.live.card.log2 + 1 ≤ R) : h.rank z ≤ R := (s.rank_le_log hz).trans bound

private theorem carry_spec [LinearOrder α] {h : Heap α} {x : Nat} {bins : List (Option Nat)}
    {rest : List Nat} {d R : Nat} (s : WorkForest h)
    (f : Frontier h (x :: bins.filterMap id ++ rest))
    (rankX : h.rank x = d) (fits : Fits h d bins) (width : d + bins.length ≤ R + 1)
    (bound : 2 * h.live.card.log2 + 1 ≤ R) :
    let r := h.carry x bins
    WorkForest r.1 ∧ Frontier r.1 (r.2.1.filterMap id ++ rest) ∧
      Frame h r.1 (x :: bins.filterMap id) ∧ Fits r.1 d r.2.1 ∧ d + r.2.1.length ≤ R + 1 ∧
      (r.2.1.filterMap id).length + r.2.2 = (bins.filterMap id).length + 1 := by
  induction bins generalizing h x d with
  | nil =>
    have := rankX ▸ rankBound s.shape ((f.2 x).mp (by simp)).1 bound
    exact ⟨s, f, Frame.refl .., ⟨fun y e => Option.some.inj e ▸ rankX, trivial⟩,
      Nat.succ_le_succ this, rfl⟩
  | cons b bs ih =>
    cases b with
    | none =>
      exact ⟨s, f, Frame.refl .., ⟨fun y e => Option.some.inj e ▸ rankX, fits.2⟩, width, rfl⟩
    | some y =>
      have fy : Frontier h (x :: y :: (bs.filterMap id ++ rest)) := f
      obtain ⟨sg, fg, fr, rz, chosen⟩ := link_spec s fy (rankX.trans (fits.1 y rfl).symm)
      have nd := fy.1
      simp only [List.nodup_cons, List.mem_cons, List.mem_append, not_or] at nd
      have sep : ∀ a ∈ bs.filterMap id, a ∉ [x, y] := by
        intro a ha hn
        rcases List.mem_pair.mp hn with rfl | rfl
        · exact nd.1.2.1 ha
        · exact nd.2.1.1 ha
      simp only [List.length_cons] at width
      let c := (h.link x y).1.carry (h.link x y).2 bs
      obtain ⟨st, ft, fr', fo, wo, co⟩ := ih sg fg (rz.trans (congrArg (· + 1) rankX))
        (fits.2.frame fr sep) (by omega) (fr.live ▸ bound)
      refine ⟨st, ft, fr.trans fr' (by simp) ?_, ⟨by simp, fo⟩, ?_, ?_⟩
      · rcases chosen with e | e <;> simp [e]
      · change d + (c.2.1.length + 1) ≤ R + 1
        dsimp only [c]
        omega
      · exact congrArg (· + 1) co

private theorem scan_spec [LinearOrder α] {h : Heap α} {bins : List (Option Nat)} {todo : List Nat}
    {R : Nat} (s : WorkForest h) (f : Frontier h (todo ++ bins.filterMap id))
    (fits : Fits h 0 bins) (width : bins.length ≤ R + 1) (bound : 2 * h.live.card.log2 + 1 ≤ R) :
    let r := h.scan bins todo
    WorkForest r.1 ∧ Frontier r.1 (r.2.1.filterMap id) ∧ r.1.live = h.live ∧
      r.1.key = h.key ∧ r.1.marked ⊆ h.marked ∧ r.2.1.length ≤ R + 1 ∧
      (r.2.1.filterMap id).length + r.2.2 = todo.length + (bins.filterMap id).length := by
  induction todo generalizing h bins with
  | nil => simpa [Heap.scan] using And.intro s (And.intro f width)
  | cons x xs ih =>
    let d := h.rank x
    let pre := bins.take d ++ List.replicate (d - bins.length) none
    let suf := bins.drop d
    have hp : pre.length = d := by
      simp only [pre, List.length_append, List.length_take, List.length_replicate]
      omega
    have ⟨ft, fd⟩ := fits_append.mp ((List.take_append_drop d bins).symm ▸ fits)
    have fs : Fits h d suf := by
      by_cases le : d ≤ bins.length
      · simpa [List.length_take, le] using fd
      · simp [suf, List.drop_eq_nil_of_le (Nat.le_of_not_le le), Fits]
    have dr : d ≤ R := rankBound s.shape ((f.2 x).mp (by simp)).1 bound
    have parts : pre.filterMap id ++ suf.filterMap id = bins.filterMap id := by
      simp only [pre, suf, List.filterMap_append,
        List.filterMap_replicate_of_none (f := id) (a := (none : Option Nat)) rfl, List.append_nil]
      rw [← List.filterMap_append, List.take_append_drop]
    have shuffled : Frontier h (x :: suf.filterMap id ++ (xs ++ pre.filterMap id)) := by
      refine f.perm (List.Perm.cons _ ?_)
      change (xs ++ bins.filterMap id).Perm (suf.filterMap id ++ (xs ++ pre.filterMap id))
      rw [← parts, ← List.append_assoc]
      exact List.perm_append_comm
    obtain ⟨sa, fa, frame, fit, w, count⟩ := carry_spec s shuffled rfl fs
      (show d + suf.length ≤ R + 1 by simp only [suf, List.length_drop]; omega) bound
    have nd := shuffled.1
    simp only [List.cons_append, List.nodup_cons, List.nodup_append, List.mem_append] at nd
    have fp : Fits h 0 pre := fits_append.mpr ⟨ft, fits_replicate_none h _ _⟩
    have preFrame := fp.frame frame fun z hz hz' => by
      rcases List.mem_cons.mp hz' with rfl | hz'
      · exact nd.1 (Or.inr (Or.inr hz))
      · exact nd.2.2.2 z hz' z (Or.inr hz) rfl
    let c := h.carry x suf
    let t := c.1.scan (pre ++ c.2.1) xs
    obtain ⟨sg, fg, live, key, marks, wo, count'⟩ := ih (bins := pre ++ c.2.1) sa
      (fa.perm (by simpa only [List.filterMap_append, List.append_assoc] using
        List.perm_append_comm (l₂ := xs ++ pre.filterMap id)))
      (fits_append.mpr ⟨preFrame, by simpa [hp] using fit⟩) (by simpa [hp] using w)
      (frame.live ▸ bound)
    refine ⟨sg, fg, live.trans frame.live, key.trans frame.key,
      fun _ hz => frame.marks (marks hz), wo, ?_⟩
    have np := congrArg List.length parts
    simp only [List.filterMap_append, List.length_append] at np count'
    change (t.2.1.filterMap id).length + (c.2.2 + t.2.2) = xs.length + 1 + _
    dsimp only [t, c] at count' ⊢
    omega

private theorem fold_min [LinearOrder α] (key : Nat → α) (rs : List Nat) (m : Option Nat) :
    let result := rs.foldl (fun m y => cheaper key m (some y)) m
    (∀ r ∈ result, r ∈ rs ∨ r ∈ m) ∧
      (result = none → rs = [] ∧ m = none) ∧
      (∀ r ∈ result, ∀ y, y ∈ rs ∨ y ∈ m → key r ≤ key y) := by
  induction rs generalizing m with
  | nil =>
    cases m <;> simp
  | cons x xs ih =>
    obtain ⟨mem, empty, min⟩ := ih (cheaper key m (some x))
    refine ⟨fun r hr => ?_, fun he => (Option.some_ne_none x (cheaper_none.mp (empty he).2).2).elim,
      fun r hr y hy => ?_⟩
    · rcases mem r hr with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · cases m <;> simp only [cheaper] at h
        · simp_all
        · split at h <;> simp_all
    · cases hz : cheaper key m (some x) with
      | none => cases (cheaper_none.mp hz).2
      | some z =>
        have le : y ∈ m ∨ y ∈ some x → key r ≤ key y := fun hy =>
          (min r hr z (Or.inr hz)).trans (cheaper_le hz hy)
        rcases hy with hy | hy
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact le (Or.inr rfl)
          · exact min r hr y (Or.inl hy)
        · exact le (Or.inl hy)

private theorem mul_log2_mono (q : Nat) {a b : Nat} (le : a ≤ b) : q * a.log2 ≤ q * b.log2 := by
  simpa only [Nat.log2_eq_log_two] using Nat.mul_le_mul_left q (Nat.log_mono_right (b := 2) le)

private theorem extract_some [LinearOrder α] {h : Heap α} (v : Valid h) {x : Nat}
    (minimum : h.minimum = some x) :
    Valid h.extract.1 ∧ h.extract.1.live.card + 1 = h.live.card ∧
      h.extract.2 + 4 * h.extract.1.potential ≤ 4 * h.potential + 20 * (1 + h.live.card.log2) := by
  have xr := v.cached x minimum
  have xl := ((v.roots.2 x).mp xr).1
  let s := removeRoot h x
  let pending := h.children x ++ h.roots.erase x
  let R := 2 * h.live.card.log2 + 1
  have ⟨ss, so, sf⟩ := removeRoot_valid v xr
  have ⟨sl, _, _, _, sm⟩ := removeRoot_fields h x
  have cs : s.live.card + 1 = h.live.card := by rw [sl, Finset.card_erase_add_one xl]
  have limit : 2 * s.live.card.log2 + 1 ≤ R :=
    Nat.succ_le_succ (mul_log2_mono 2 (show s.live.card ≤ h.live.card by omega))
  obtain ⟨sg, fg, live, _, marks, width, count⟩ := scan_spec (h := s) (R := R) (bins := [])
    (todo := pending) ⟨ss, so⟩ (by simpa using sf) trivial (by simp) limit
  let g := (s.scan [] pending).1
  let bins := (s.scan [] pending).2.1
  let links := (s.scan [] pending).2.2
  let roots := bins.filterMap id
  let z := roots.foldl (fun m y => cheaper g.key m (some y)) none
  let out := { g with roots := roots, minimum := z }
  have eq : h.extract = (out,
      1 + (h.children x).length + 2 * pending.length + 2 * links + 2 * bins.length +
        roots.length) := by
    simp only [Heap.extract, minimum]
    rfl
  -- Restore the physical root list and cached minimum after the final bin scan.
  have ⟨mem, empty, least⟩ := fold_min g.key roots none
  have good : Valid out := by
    refine ⟨⟨⟨sg.shape.forest.nodup, sg.shape.forest.edge, sg.shape.forest.acc⟩,
      sg.shape.order, sg.shape.marks⟩, fg, fun r hr => by simpa using mem r hr,
      fun e => (empty e).1, sg.order, fun r hr y hy => ?_⟩
    obtain ⟨a, ha, p, path⟩ := sg.shape.forest.reaches_root hy
    have keyPath := ReflTransGen.lift (p := (· ≥ ·)) g.key (fun _ _ e => sg.order e) y a path
    rw [reflTransGen_eq_self] at keyPath
    exact (least r hr a (Or.inl ((fg.2 a).mpr ⟨ha, p⟩))).trans keyPath
  have mk : out.marked.card ≤ h.marked.card :=
    Finset.card_le_card fun y hy => ((sm y).mp (marks hy)).1
  have rank : (h.children x).length ≤ R := v.shape.rank_le_log xl
  have nr : roots.length ≤ bins.length := List.length_filterMap_le ..
  have pendingLen : pending.length + 1 = (h.children x).length + h.roots.length := by
    have pos := List.length_pos_of_mem xr
    simp only [pending, List.length_append, List.length_erase_of_mem xr]
    omega
  rw [eq]
  refine ⟨good, (congrArg (Finset.card · + 1) live).trans cs, ?_⟩
  -- Each collision eliminates one candidate, so `pending = roots + links`. Four credits
  -- per old root pay the linear scan and link charges; only promotions and bin width remain.
  change _ + 4 * (roots.length + 2 * out.marked.card) ≤ 4 * (h.roots.length + 2 * h.marked.card) + _
  change roots.length + links = pending.length + 0 at count
  change bins.length ≤ R + 1 at width
  omega

private theorem extract_none [LinearOrder α] {h : Heap α} (hm : h.minimum = none) :
    h.extract = (h, 1) := by simp [Heap.extract, hm]

private def charged (h : Heap α) (op : Op α) : Nat :=
  match op with
  | .extractMin _ => if h.minimum = none then 0 else 1
  | _ => 0

private theorem step_bounds [LinearOrder α] {h h' : Heap α} {op : Op α} {c : Nat}
    (v : Valid h) (step : Step h op h' c) :
    Valid h' ∧ h'.live.card + charged h op = h.live.card + op.insertions ∧
      c + 4 * h'.potential ≤ 4 * h.potential + 20 * (1 + charged h op * h.live.card.log2) := by
  cases step with
  | insert x k fresh =>
    refine ⟨v.insert k fresh, ?_, ?_⟩
    · simp [Heap.insert, charged, Op.insertions, Finset.card_insert_of_notMem fresh]
    · simp [Heap.insert, charged, Heap.potential]
      omega
  | decrease x k hx lower =>
    obtain ⟨valid, live⟩ := v.decrease hx k lower
    refine ⟨valid, by simp [live, charged, Op.insertions], ?_⟩
    · have := Heap.decrease_potential h x k
      simp only [charged, Nat.zero_mul, Nat.add_zero, Nat.mul_one]
      omega
  | findMin =>
    refine ⟨v, ?_, ?_⟩ <;> simp [charged, Op.insertions]
    omega
  | extractMin =>
    cases hm : h.minimum with
    | none =>
      refine ⟨?_, ?_, ?_⟩ <;> simp [extract_none hm, hm, charged, Op.insertions, v]
      omega
    | some x =>
      simpa [charged, hm, Op.insertions] using extract_some v hm

private theorem step_allowance [LinearOrder α] {h h' : Heap α} {op : Op α} {c : Nat}
    (v : Valid h) (step : Step h op h' c) :
    c + 4 * h'.potential ≤ 4 * h.potential + 20 * op.allowance h.live.card := by
  apply (step_bounds v step).2.2.trans
  gcongr
  cases op with
  | extractMin =>
    simp only [charged, Op.allowance]
    split <;> simp
  | insert | decrease | findMin => simp [charged, Op.allowance]

private theorem meld_credit [LinearOrder α] {h g : Heap α} (v : Valid h) (vg : Valid g)
    (sep : Disjoint h.live g.live) : (h.meld g).potential = h.potential + g.potential := by
  apply Heap.potential_meld
  exact Finset.disjoint_left.mpr fun _ a b =>
    Finset.disjoint_left.mp sep (v.shape.marks a).1 (vg.shape.marks b).1

-- `q` counts just successful removals. A separate conservation law, rather than an
-- upper bound of `m` logarithmic charges, keeps the total logarithmic term at `n log₂ n`.
private theorem history_budget [LinearOrder α] {e : Bool} {h : Heap α} {m n w : Nat}
    (hist : History e h m n w) : Valid h ∧ ∃ q,
      h.live.card + q = n ∧ w + 4 * h.potential ≤ 20 * (m + q * n.log2) := by
  induction hist with
  | empty dummy => exact ⟨Valid.empty dummy, 0, by simp [Heap.empty, Heap.potential]⟩
  | @next h h' m n w c op past _ step ih =>
    obtain ⟨v, q, size, budget⟩ := ih
    obtain ⟨v', delta, b⟩ := step_bounds v step
    let n' := n + op.insertions
    let a := charged h op
    refine ⟨v', q + a, by omega, ?_⟩
    have qBound := mul_log2_mono q (show n ≤ n' by omega)
    have aBound := mul_log2_mono a (show h.live.card ≤ n' by omega)
    have q' : (q + a) * n'.log2 = q * n'.log2 + a * n'.log2 := Nat.add_mul ..
    change w + c + 4 * h'.potential ≤ 20 * (m + 1 + (q + a) * n'.log2)
    change c + 4 * h'.potential ≤ 4 * h.potential + 20 * (1 + a * h.live.card.log2) at b
    omega
  | @meld h g m n w m' n' w' _ _ _ sep ih ih' =>
    obtain ⟨v, q, size, budget⟩ := ih
    obtain ⟨vg, q', size', budget'⟩ := ih'
    refine ⟨v.meld vg sep, q + q', ?_, ?_⟩
    · change (h.live ∪ g.live).card + (q + q') = n + n'
      rw [Finset.card_union_of_disjoint sep]
      omega
    · rw [meld_credit v vg sep, Nat.add_mul]
      have hq := mul_log2_mono q (Nat.le_add_right n n')
      have hg := mul_log2_mono q' (Nat.le_add_left n' n)
      omega

/-- **Rank bound and amortized costs of marked Fibonacci heaps.** Starting from empty, for every
live node of rank `k`, its current children, indexed from zero in link order, have rank at least
`i - 1` at index `i`. Its subtree contains at least the `(k + 2)`-nd Fibonacci number of distinct
live nodes, at least the golden ratio to the power `k`. Thus `k` is at most the base-golden-ratio
logarithm of the live size. With four units per root-plus-twice-marks credit, insertion, meld,
cached minimum lookup and decrease-key have bounded amortized work; extraction from size `s`
costs at most a constant times `1 + floor(log₂ s)` amortized. There is one uniform constant for
all legal histories: actual work for `m` operations with `n` insertions is at most that constant
times `m + n * floor(log₂ n)`, with binary logarithm zero at zero. Core histories are the
insert/extract-min/decrease-key theorem of Wayne, slide 3; extended histories also allow queries
and consume both disjoint inputs to every meld (slide 72). These bounds concern the handle
primitives, not the evaluation of a persistent forest. -/
public theorem rank_and_amortized_costs :
    ∃ C : Nat, ∀ {α : Type u} [LinearOrder α] {e : Bool} {h : Heap α} {m n w : Nat},
      History e h m n w →
      (∀ x ∈ h.live,
        (∀ (i : Nat) (hi : i < (h.children x).length),
          i ≤ h.rank (h.children x)[i] + 1) ∧
        (∃ t : FibonacciTree Nat, h.View t ∧ t.root = x ∧ t.elements.Nodup ∧
          (∀ y ∈ t.elements, y ∈ h.live) ∧ Nat.fib (h.rank x + 2) ≤ t.elements.card) ∧
        Real.goldenRatio ^ h.rank x ≤ (Nat.fib (h.rank x + 2) : ℝ) ∧
        (h.rank x : ℝ) ≤ Real.logb Real.goldenRatio h.live.card) ∧
      (∀ {op : Op α} {h' : Heap α} {c : Nat}, Step h op h' c →
        c + 4 * h'.potential ≤ 4 * h.potential + C * op.allowance h.live.card) ∧
      (∀ {g : Heap α} {e' : Bool} {m' n' w' : Nat}, History e' g m' n' w' →
        Disjoint h.live g.live → 2 + 4 * (h.meld g).potential ≤
          4 * (h.potential + g.potential) + C) ∧
      w ≤ C * (m + n * n.log2) := by
  exact ⟨20, fun {α} _ {e h m n w} hist => by
    obtain ⟨v, q, count, budget⟩ := history_budget hist
    refine ⟨?_, step_allowance v, ?_, ?_⟩
    · intro x hx
      refine ⟨?_, v.shape.subtree hx, golden_pow_le_fib _, ?_⟩
      · intro i hi
        have ordered := v.shape.order x hx i hi (by simp)
        have small := loss_le_one h (h.children x)[i]
        omega
      · have pos : 0 < (h.live.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨x, hx⟩
        apply (Real.le_logb_iff_rpow_le Real.one_lt_goldenRatio pos).mpr
        rw [Real.rpow_natCast]
        exact (golden_pow_le_fib _).trans (by exact_mod_cast v.shape.fib_bound hx)
    · intro g _ _ _ _ other sep
      rw [meld_credit v (history_budget other).1 sep]
      omega
    · have mul := Nat.mul_le_mul_right n.log2 (show q ≤ n by omega)
      omega⟩

end Cslib.Algorithms.Lean.MarkedFibonacci
