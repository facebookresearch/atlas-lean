/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # The base vertices used by a family of walk labels -/

@[expose] public section
namespace IndependentFootprint

/-- **An edge-free set, including its internal pairs.**
No ordered pair of vertices in the set is related by $E$. On a simple undirected graph
this is the usual independent-set predicate. Loops, if supplied, disqualify their vertex.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §18.3, proof of Lemma 18.20, pp. 362–363,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the base independence condition
in the argument with walk tuples. -/
def free {V : Type*} (E : V → V → Prop) (S : Finset V) := ∀ x ∈ S, ∀ y ∈ S, ¬E x y

/-- **All base vertices touched by a selected finite family of labels.**
Each label may represent a walk, with repeated visits collapsed in its support. Distinct
labels are not collapsed even if their supports coincide. Empty selections touch no vertex.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §18.3, proof of Lemma 18.20, pp. 362–363,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the union of visited vertices
used in the source proof. -/
def footprint {W V : Type*} [DecidableEq V] (support : W → Finset V) (T : Finset W) :=
  T.biUnion support

/-- **Compatibility of lifted labels is equivalent to independence of their footprint.**
Every selected label must be internally edge-free. For every two distinct labels, no pair
from the first and second supports may form a base edge. This includes both ordered choices
of the two labels and handles singleton families rather than treating them as vacuously valid.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §18.3, proof of Lemma 18.20, pp. 362–363,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This states explicitly the internal
condition in the source's union-of-tuples argument. -/
theorem independent_iff {W V : Type*} [DecidableEq V] (E : V → V → Prop) (S : W → Finset V)
    (T : Finset W) : free E (footprint S T) ↔
    (∀ i ∈ T, free E (S i)) ∧
    (∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, ¬E x y) := by
  classical
  have inc {i x} (h : i ∈ T) (v : x ∈ S i) : x ∈ footprint S T := Finset.mem_biUnion.mpr ⟨i,h,v⟩
  constructor
  · intro h; exact ⟨fun _ hi _ hx _ hy => h _ (inc hi hx) _ (inc hi hy),
      fun _ hi _ hj _ _ hx _ hy => h _ (inc hi hx) _ (inc hj hy)⟩
  · rintro ⟨self,cross⟩ x hx y hy
    obtain ⟨i,hi,xi⟩ := Finset.mem_biUnion.mp hx; obtain ⟨j,hj,yj⟩ := Finset.mem_biUnion.mp hy
    by_cases eq : i=j
    · subst j; exact self i hi x xi y yj
    · exact cross i hi j hj eq x xi y yj

/-- **All supported labels can be taken at once for an independent base set.**
For a finite pool of labels, a compatible selection of at least $k$ exists exactly when
an independent set of base vertices contains the entire support of at least $k$ pool labels.
Consequently the two optimizations have the same threshold for every $k$. No expansion or
probabilistic hypothesis is needed for this combinatorial part of the argument.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §18.3, proof of Lemma 18.20, pp. 362–363,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This extracts the exact finite
optimization principle from the proof of Lemma 18.20. -/
theorem optimum {W V : Type*} [DecidableEq V] (E : V → V → Prop)
    (S : W → Finset V) (pool : Finset W) (k : Nat) :
    (∃ T ⊆ pool, k ≤ T.card ∧ free E (footprint S T)) ↔
    ∃ B : Finset V, free E B ∧ k ≤ (pool.filter (fun i => S i ⊆ B)).card := by
  constructor
  · rintro ⟨T,sub,size,h⟩; refine ⟨_,h,size.trans (Finset.card_le_card ?_)⟩
    intro i hi; exact Finset.mem_filter.mpr ⟨sub hi,fun _ hx => Finset.mem_biUnion.mpr ⟨i,hi,hx⟩⟩
  · rintro ⟨B,h,size⟩; refine ⟨_,Finset.filter_subset _ _,size,?_⟩; intro x hx y hy
    obtain ⟨i,hi,v⟩ := Finset.mem_biUnion.mp hx; obtain ⟨j,hj,w⟩ := Finset.mem_biUnion.mp hy
    exact h _ ((Finset.mem_filter.mp hi).2 v) _ ((Finset.mem_filter.mp hj).2 w)

end IndependentFootprint
