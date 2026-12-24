/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! # Capacity of a set selected after observing its hash -/

@[expose] public section
namespace HashCapacity

/-- **The capacity of a group of buckets counts available domain points hashing into them.**
The finite set of available inputs need not be the entire input type. Unused bucket names
contribute zero, and each domain point contributes once regardless of hash collisions.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §8.4.1, Note 8.13, p. 154, <https://theory.cs.princeton.edu/complexity/book.pdf>. This
supplies exact bucket capacities for the fixed-map example. -/
def capacity {X Y : Type*} [DecidableEq Y] (h : X → Y) (D : Finset X) (B : Finset Y) :=
  (D.filter (fun x => h x ∈ B)).card

/-- **An adaptive set fits into a prescribed bucket budget exactly when capacity suffices.**
Given a fixed map on a finite domain, a subset of $m$ points with at most $r$ distinct
outputs exists exactly when one can choose at most $r$ attained buckets of total capacity
at least $m$. In particular a one-bucket collapse of positive size is possible exactly
when one fiber is large enough. If the domain has more than $b(m-1)$ points and there
are at most $b$ attained buckets, such a collapse is guaranteed for $m>0$.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §8.4.1, Note 8.13, p. 154, <https://theory.cs.princeton.edu/complexity/book.pdf>. The
note points out a bad set can be chosen after seeing the hash. The capacity criterion (the
first two conjuncts) is proved here without randomizing the map. The final guarantee is the
generalized pigeonhole principle; the note states the case of a map $\{0,1\}^n\to\{0,1\}^k$
with $k<n/2$ and a set of size $2^k$ all of whose members map to one element. -/
theorem packable {X Y : Type*} [DecidableEq Y] (h : X → Y) (D : Finset X)
    (m r b : Nat) (positive : 0 < m) :
    ((∃ S ⊆ D, S.card=m ∧ (S.image h).card ≤ r) ↔
      ∃ B ⊆ D.image h, B.card ≤ r ∧ m ≤ capacity h D B) ∧
    ((∃ S ⊆ D, S.card=m ∧ (S.image h).card=1) ↔
      ∃ y ∈ D.image h, m ≤ capacity h D {y}) ∧
    ((D.image h).card ≤ b → b*(m-1)<D.card → ∃ S ⊆ D, S.card=m ∧ (S.image h).card=1) := by
  have core (k : Nat) : (∃ S ⊆ D, S.card=m ∧ (S.image h).card ≤ k) ↔
      ∃ B ⊆ D.image h, B.card ≤ k ∧ m ≤ capacity h D B := by
    constructor
    · rintro ⟨S,sub,eq,small⟩; refine ⟨S.image h,Finset.image_subset_image sub,small,?_⟩
      rw [←eq]; apply Finset.card_le_card; intro x hx
      exact Finset.mem_filter.mpr ⟨sub hx,Finset.mem_image_of_mem _ hx⟩
    · rintro ⟨B,_,small,cap⟩
      obtain ⟨S,sub,sz⟩ := Finset.exists_subset_card_eq cap
      refine ⟨S,fun x hx => (Finset.mem_filter.mp (sub hx)).1,sz,?_⟩
      exact (Finset.card_le_card (Finset.image_subset_iff.mpr (fun x hx =>
        (Finset.mem_filter.mp (sub hx)).2))).trans small
  have single : (∃ S ⊆ D, S.card=m ∧ (S.image h).card=1) ↔
      ∃ y ∈ D.image h, m ≤ capacity h D {y} := by
    constructor
    · rintro ⟨S,sub,sz,one⟩; obtain ⟨y,eq⟩ := Finset.card_eq_one.mp one
      have cap : S ⊆ D.filter (fun x => h x ∈ ({y}:Finset Y)) := by
        intro x hx; exact Finset.mem_filter.mpr ⟨sub hx,eq ▸ Finset.mem_image_of_mem h hx⟩
      exact ⟨y,Finset.image_subset_image sub (eq ▸ Finset.mem_singleton_self _),
        sz ▸ Finset.card_le_card cap⟩
    · rintro ⟨y,memb,cap⟩
      obtain ⟨S,sub,sz,le⟩ := (core 1).2 ⟨{y},by simpa using memb,by simp,cap⟩
      have pos := (Finset.card_pos.mp (show 0<S.card by omega)).image h
      exact ⟨S,sub,sz,by have := Finset.card_pos.mpr pos; omega⟩
  refine ⟨core _,single,?_⟩; intro few many; apply single.2
  have big : (D.image h).card*(m-1)<D.card := lt_of_le_of_lt (Nat.mul_le_mul_right _ few) many
  obtain ⟨y,mem,lt⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s:=D) (t:=D.image h) (f:=h) (fun _ hx => Finset.mem_image_of_mem _ hx) big
  exact ⟨y,mem,by simp [capacity]; omega⟩

end HashCapacity
