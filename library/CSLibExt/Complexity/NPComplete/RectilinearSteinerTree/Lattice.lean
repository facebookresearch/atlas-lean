/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module


public import CSLibExt.Complexity.NPComplete.RectilinearSteinerTree.Networks
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Unit-step characterization of a rectilinear length budget

Each positive-length link of an arbitrary tree can be replaced by a unit-step path.
Overlaps can only decrease the number of sites. Conversely a unit-connected finite
set admits a spanning tree with one fewer edge than sites.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree

open SimpleGraph Finset

local notation "Pt" => (ℤ × ℤ)

/-- A predicate is constant along all unit steps in a finite set. -/
def Stable (s : Finset Pt) (p : Pt → Prop) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, rectilinear x y ≤ 1 → (p x ↔ p y)

/-- Unit lattice connectivity, tested by predicates constant along unit steps. -/
def Joined (s : Finset Pt) : Prop :=
  ∀ p : Pt → Prop, Stable s p → ∀ x ∈ s, ∀ y ∈ s, p x ↔ p y

private theorem between (x y : Pt) (hne : x ≠ y) :
    ∃ u : Finset Pt, (u.card : ℤ) + 1 ≤ rectilinear x y ∧ Joined (insert x (insert y u)) := by
  have pos : 0 < rectilinear x y := by
    simp only [ne_eq, Prod.ext_iff, rectilinear, abs_eq_max_neg] at *
    omega
  by_cases h : rectilinear x y ≤ 1
  · refine ⟨∅, by simp; omega, fun p st ↦ ?_⟩
    have eq := st x (by simp) y (by simp) h
    simp [eq]
  have step : ∃ z : Pt, rectilinear x z = 1 ∧ rectilinear z y + 1 = rectilinear x y := by
    simp only [rectilinear, abs_eq_max_neg] at h ⊢
    rcases lt_trichotomy x.1 y.1 with lt | eq | gt
    · exact ⟨(x.1 + 1, x.2), by simp only; omega⟩
    · rcases le_or_gt x.2 y.2 with le | gt
      · exact ⟨(x.1, x.2 + 1), by simp only; omega⟩
      · exact ⟨(x.1, x.2 - 1), by simp only; omega⟩
    · exact ⟨(x.1 - 1, x.2), by simp only; omega⟩
  obtain ⟨z, hxz, hz⟩ := step
  have hzy : z ≠ y := by
    intro eq
    rw [eq, show rectilinear y y = 0 by simp [rectilinear]] at hz
    omega
  obtain ⟨u, hu, join⟩ := between z y hzy
  refine ⟨insert z u, by have := card_insert_le z u; omega, ?_⟩
  rw [insert_comm y z]
  intro p st
  have eq := st x (by simp) z (by simp) hxz.le
  have same := join p fun a ha b hb ↦
    st a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)
  have all : ∀ a ∈ insert x (insert z (insert y u)), p a ↔ p z := by
    intro a ha
    rcases mem_insert.mp ha with rfl | h'
    · exact eq
    · exact same a h' z (mem_insert_self ..)
  exact fun a ha b hb ↦ (all a ha).trans (all b hb).symm
termination_by (rectilinear x y).toNat
decreasing_by omega

private theorem expandTree {v : Finset Pt} {T : SimpleGraph v} (ht : T.IsTree) :
    ∃ s : Finset Pt, v ⊆ s ∧ Joined s ∧ (s.card : ℤ) ≤ totalWeight T + 1 := by
  classical
  have paths (e : Sym2 v) : ∃ u : Finset Pt, ∀ x y : v, e = s(x, y) → T.Adj x y →
      (u.card : ℤ) + 1 ≤ edgeWeight e ∧ Joined (insert x.val (insert y.val u)) := by
    induction e using Sym2.inductionOn with
    | _ a b =>
      by_cases h : a = b
      · subst b
        refine ⟨∅, ?_⟩
        rintro x y eq adj
        rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact (adj.ne rfl).elim
      obtain ⟨u, hu, hj⟩ := between a.val b.val (fun e ↦ h (Subtype.ext e))
      refine ⟨u, ?_⟩
      intro x y eq _
      rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hu, hj⟩
      · refine ⟨hu, ?_⟩
        rw [insert_comm]
        exact hj
  choose u paths using paths
  let s := v ∪ T.edgeFinset.biUnion u
  have sub : v ⊆ s := subset_union_left
  have added (a b : v) (adj : T.Adj a b) : insert a.val (insert b.val (u s(a, b))) ⊆ s := by
    refine insert_subset (sub a.property) (insert_subset (sub b.property) ?_)
    exact fun x hx ↦ mem_union_right _ (mem_biUnion.mpr ⟨_, mem_edgeFinset.mpr adj, hx⟩)
  refine ⟨s, sub, ?_, ?_⟩
  · intro p st
    have along (a b : v) (h : T.Adj a b) :=
      (paths _ a b rfl h).2 p fun x hx y hy ↦ st _ (added a b h hx) _ (added a b h hy)
    have lift (x : Pt) (hx : x ∈ s) : ∃ a : v, p x ↔ p a := by
      rcases mem_union.mp hx with h | h
      · exact ⟨⟨x, h⟩, Iff.rfl⟩
      obtain ⟨e, he, hx⟩ := mem_biUnion.mp h
      induction e using Sym2.inductionOn with
      | _ a b => exact ⟨a, along a b (mem_edgeFinset.mp he) _ (by simp [hx]) _ (by simp)⟩
    intro x hx y hy
    obtain ⟨a, ha⟩ := lift x hx
    obtain ⟨b, hb⟩ := lift y hy
    have go := propagate ht.connected (fun x ↦ p x.val) fun i j e ↦
      (along i j e i.val (by simp) j.val (by simp)).mp
    exact ha.trans ((Iff.intro (go a b) (go b a)).trans hb.symm)
  · have bound : (∑ e ∈ T.edgeFinset, (((u e).card : ℤ) + 1)) ≤ totalWeight T := by
      rw [totalWeight_eq_sum]
      apply sum_le_sum
      intro e he
      induction e using Sym2.inductionOn with
      | _ x y => exact (paths _ x y rfl (mem_edgeFinset.mp he)).1
    rw [sum_add_distrib, ← Nat.cast_sum, sum_const, nsmul_eq_mul, mul_one] at bound
    have card := ht.card_edgeFinset
    rw [Fintype.card_coe] at card
    have hc : s.card ≤ v.card + ∑ e ∈ T.edgeFinset, (u e).card :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
    omega

private theorem unitTree {s : Finset Pt} (hs : s.Nonempty) (h : Joined s) :
    ∃ T : SimpleGraph s, T.IsTree ∧ totalWeight T + 1 = (s.card : ℤ) := by
  classical
  let G : SimpleGraph s :=
    { Adj := fun a b ↦ rectilinear a b = 1
      symm := by
        constructor
        intro a b
        simp only [rectilinear, abs_sub_comm (a : Pt).1 (b : Pt).1,
          abs_sub_comm (a : Pt).2 (b : Pt).2, imp_self]
      loopless := ⟨fun a ↦ by simp [rectilinear]⟩ }
  have hc : G.Connected := by
    have : Nonempty s := hs.to_subtype
    constructor
    intro x y
    let p (a : Pt) := ∃ i : s, i.val = a ∧ G.Reachable x i
    have step (a : Pt) (ha : a ∈ s) (b : Pt) (hb : b ∈ s)
        (d : rectilinear a b ≤ 1) (pa : p a) : p b := by
      obtain ⟨i, rfl, r⟩ := pa
      by_cases e : i.val = b
      · exact ⟨i, e, r⟩
      have adj : G.Adj i ⟨b, hb⟩ := by
        change rectilinear i.val b = 1
        simp only [rectilinear, abs_eq_max_neg, Prod.ext_iff] at e d ⊢
        omega
      exact ⟨_, rfl, r.trans adj.reachable⟩
    have st : Stable s p := by
      intro a ha b hb d
      exact ⟨step a ha b hb d, step b hb a ha (by simpa [rectilinear, abs_sub_comm] using d)⟩
    obtain ⟨i, e, hi⟩ := (h p st _ x.property _ y.property).mp ⟨x, rfl, .refl _⟩
    exact (Subtype.ext e : i = y) ▸ hi
  obtain ⟨T, le, ht⟩ := hc.exists_isTree_le
  refine ⟨T, ht, ?_⟩
  have hu (e : Sym2 s) (he : e ∈ T.edgeFinset) : edgeWeight e = 1 := by
    induction e using Sym2.inductionOn with
    | _ a b => exact le (mem_edgeFinset.mp he)
  rw [totalWeight_eq_sum, sum_congr rfl hu, sum_const, nsmul_eq_mul, mul_one]
  have he := ht.card_edgeFinset
  rw [Fintype.card_coe] at he
  exact_mod_cast he

/-- With at least one terminal, feasibility is equivalent to inclusion in a unit-connected
finite lattice set of cardinality at most the budget plus one. -/
theorem feasible_iff_joined {i : RectilinearSteinerTreeInstance} (hi : (points i).Nonempty) :
    RectilinearSteinerTreeFeasible i ↔ ∃ s : Finset Pt, points i ⊆ s ∧ Joined s ∧
      s.card ≤ i.2 + 1 := by
  constructor
  · rintro ⟨q, T, ht, cost⟩
    obtain ⟨s, sub, h, card⟩ := expandTree ht
    exact ⟨s, subset_union_left.trans sub, h, by omega⟩
  · rintro ⟨s, sub, h, card⟩
    obtain ⟨T, ht, w⟩ := unitTree (hi.mono sub) h
    refine ⟨s, ?_⟩
    rw [union_eq_right.mpr sub]
    exact ⟨T, ht, by omega⟩

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree
