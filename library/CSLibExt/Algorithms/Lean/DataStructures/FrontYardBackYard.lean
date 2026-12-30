/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card

/-!
# Front-yard and back-yard hash tables

In the front-yard/back-yard design, a hash table keeps a *front yard* of bins of bounded
capacity, with one hash function choosing the bin of each key, and a *back yard*: a separate
dictionary for the keys that met a full bin. A query looks in the key's bin, then in the back
yard. This file models one state of such a table, the insertion rule and deletion with an
unmanaged back yard. How the back yard is implemented is not modeled, and neither is any
probability. The sizing of the front yard and the bin capacity of Iceberg hashing are in
`CSLibExt.Algorithms.Lean.DataStructures.FrontYardBackYardSizing`.

## Main definitions

* `Table`: a front yard of bins with a capacity and a hash function, and a back yard.
* `Table.Mem`: the query, a key is in its bin or in the back yard.
* `Table.empty`, `Table.insert` and `Table.erase`: the empty table, insertion into the bin
  when it has room and into the back yard otherwise, and deletion, which never moves a key
  out of the back yard.

The definitions are not exposed; the lemmas of this file describe them for other modules.

## References

* M. A. Bender, A. Conway, M. Farach-Colton, W. Kuszmaul and G. Tagliavini, *Iceberg
  Hashing: Optimizing Many Hash-Table Criteria at Once*, J. ACM 70(6) (2023) (not read;
  unverified); read in arXiv:2109.04548v3, whose numbering and pages are used: §1, p. 2, and
  §2, pp. 5–6.
-/

public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.FrontYardBackYard

/-- **Front-yard and back-yard hash table design.** A front-yard/back-yard hash table on keys
from a type $U$ has a *front yard* of `numBins` bins, each holding at most `binCapacity` keys,
a single hash function `hash` that sends every key to one bin, and a *back yard* `backYard`,
a separate set of keys. A key in bin $i$ hashes to $i$, and no key is in both a bin and the
back yard. A query looks in the key's bin and then in the back yard (`Table.Mem`). A new key
goes to its bin when the bin has room and to the back yard otherwise (`Table.insert`). The
back yard is *unmanaged*: a key stays there even after its bin has room again
(`Table.erase`). For $n$ keys the front yard has $n/h$ bins whose capacity is somewhat above
the mean load $h$ (`Table.IsSizedFor`, in the sizing module); the back yard is meant to hold
only $o(n)$ keys, so it can use a less space-efficient structure, a goal about the hash
function that this model does not state.

Source: M. A. Bender, A. Conway, M. Farach-Colton, W. Kuszmaul and G. Tagliavini, *Iceberg
Hashing: Optimizing Many Hash-Table Criteria at Once*, J. ACM 70(6) (2023) (not read;
unverified); read in arXiv:2109.04548v3, whose numbering and pages are used: §1, p. 2
(backyarding), and §2, pp. 5–6 (the front yard, the unmanaged backyard and the Iceberg
Game). -/
structure Table (U : Type*) where
  /-- The number of bins of the front yard. -/
  numBins : ℕ
  /-- The largest number of keys that a bin holds. -/
  binCapacity : ℕ
  /-- The hash function, which sends each key to one bin. -/
  hash : U → Fin numBins
  /-- The keys stored in each bin of the front yard. -/
  frontYard : Fin numBins → Finset U
  /-- The keys stored in the back yard. -/
  backYard : Finset U
  /-- A key stored in bin `i` hashes to `i`. -/
  hash_eq_of_mem : ∀ (i : Fin numBins) (x : U), x ∈ frontYard i → hash x = i
  /-- No bin holds more than `binCapacity` keys. -/
  card_frontYard_le : ∀ i : Fin numBins, (frontYard i).card ≤ binCapacity
  /-- No key is stored both in a bin and in the back yard. -/
  disjoint_backYard : ∀ i : Fin numBins, Disjoint (frontYard i) backYard

namespace Table

variable {U : Type*}

/-- **Query.** A key is stored in a front-yard/back-yard table when it is in the bin it hashes
to or in the back yard; a query looks in these two places, in this order. -/
def Mem (T : Table U) (x : U) : Prop :=
  x ∈ T.frontYard (T.hash x) ∨ x ∈ T.backYard

/-- A key is stored exactly when it is in its bin or in the back yard. -/
theorem mem_iff (T : Table U) (x : U) :
    T.Mem x ↔ x ∈ T.frontYard (T.hash x) ∨ x ∈ T.backYard :=
  Iff.rfl

/-- Membership in a front-yard/back-yard table is decidable when equality of keys is. -/
instance [DecidableEq U] (T : Table U) (x : U) : Decidable (T.Mem x) :=
  decidable_of_iff _ (mem_iff T x).symm

/-- **Empty table.** The table with the given bins, capacity and hash function, in which every
bin and the back yard are empty. -/
def empty (numBins binCapacity : ℕ) (hash : U → Fin numBins) : Table U where
  numBins := numBins
  binCapacity := binCapacity
  hash := hash
  frontYard := fun _ => ∅
  backYard := ∅
  hash_eq_of_mem := fun _ _ hx => absurd hx (Finset.notMem_empty _)
  card_frontYard_le := fun _ => by simp
  disjoint_backYard := fun _ => Finset.disjoint_empty_left _

/-- The empty table stores no key. -/
theorem not_mem_empty (numBins binCapacity : ℕ) (hash : U → Fin numBins) (x : U) :
    ¬ (empty numBins binCapacity hash).Mem x := by
  simp [Mem, empty]

/-- The empty table has the given number of bins. -/
theorem numBins_empty (numBins binCapacity : ℕ) (hash : U → Fin numBins) :
    (empty numBins binCapacity hash).numBins = numBins := by
  rw [Table.empty]

/-- The empty table has the given bin capacity. -/
theorem binCapacity_empty (numBins binCapacity : ℕ) (hash : U → Fin numBins) :
    (empty numBins binCapacity hash).binCapacity = binCapacity := by
  rw [Table.empty]

/-- The empty table sends each key to the bin that the given hash function chooses. -/
theorem val_hash_empty (numBins binCapacity : ℕ) (hash : U → Fin numBins) (x : U) :
    ((empty numBins binCapacity hash).hash x : ℕ) = hash x := by
  rw [Table.empty]

/-- **Insertion.** A key that is not yet stored goes to its bin when the bin holds fewer than
`binCapacity` keys, and to the back yard otherwise. Inserting a stored key leaves the table
unchanged. -/
def insert [DecidableEq U] (T : Table U) (x : U) : Table U :=
  if hx : T.Mem x then T
  else if hroom : (T.frontYard (T.hash x)).card < T.binCapacity then
    { T with
      frontYard :=
        Function.update T.frontYard (T.hash x) (Insert.insert x (T.frontYard (T.hash x)))
      hash_eq_of_mem := by
        intro i y hy
        by_cases hi : i = T.hash x
        · subst hi
          rw [Function.update_self] at hy
          rcases Finset.mem_insert.1 hy with rfl | hy
          · rfl
          · exact T.hash_eq_of_mem _ _ hy
        · rw [Function.update_of_ne hi] at hy
          exact T.hash_eq_of_mem _ _ hy
      card_frontYard_le := by
        intro i
        by_cases hi : i = T.hash x
        · subst hi
          rw [Function.update_self]
          exact (Finset.card_insert_le _ _).trans hroom
        · rw [Function.update_of_ne hi]
          exact T.card_frontYard_le i
      disjoint_backYard := by
        intro i
        by_cases hi : i = T.hash x
        · subst hi
          rw [Function.update_self, Finset.disjoint_insert_left]
          exact ⟨fun h => hx (Or.inr h), T.disjoint_backYard _⟩
        · rw [Function.update_of_ne hi]
          exact T.disjoint_backYard i }
  else
    { T with
      backYard := Insert.insert x T.backYard
      disjoint_backYard := by
        intro i
        rw [Finset.disjoint_insert_right]
        refine ⟨fun h => hx (Or.inl ?_), T.disjoint_backYard i⟩
        rw [T.hash_eq_of_mem i x h]
        exact h }

/-- **Deletion with an unmanaged back yard.** Deleting a key removes it from its bin and from
the back yard; no other key moves, so a key in the back yard stays there even when the
deletion frees space in its bin. -/
def erase [DecidableEq U] (T : Table U) (x : U) : Table U where
  numBins := T.numBins
  binCapacity := T.binCapacity
  hash := T.hash
  frontYard := fun i => (T.frontYard i).erase x
  backYard := T.backYard.erase x
  hash_eq_of_mem := fun i y hy => T.hash_eq_of_mem i y (Finset.mem_of_mem_erase hy)
  card_frontYard_le := fun i => (Finset.card_erase_le).trans (T.card_frontYard_le i)
  disjoint_backYard := fun i =>
    (T.disjoint_backYard i).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)

section Lemmas

variable [DecidableEq U]

/-- Inserting a stored key leaves the table unchanged. -/
theorem insert_of_mem {T : Table U} {x : U} (hx : T.Mem x) : T.insert x = T := by
  rw [Table.insert]
  simp only [hx, ↓reduceDIte]

/-- Insertion keeps the number of bins. -/
theorem numBins_insert (T : Table U) (x : U) : (T.insert x).numBins = T.numBins := by
  rw [Table.insert]
  split_ifs <;> rfl

/-- Insertion keeps the bin capacity. -/
theorem binCapacity_insert (T : Table U) (x : U) :
    (T.insert x).binCapacity = T.binCapacity := by
  rw [Table.insert]
  split_ifs <;> rfl

/-- Insertion keeps the bin of every key. -/
theorem val_hash_insert (T : Table U) (x y : U) : ((T.insert x).hash y : ℕ) = T.hash y := by
  rw [Table.insert]
  by_cases hx : T.Mem x
  · rw [dite_eq_left hx]
  · by_cases hroom : (T.frontYard (T.hash x)).card < T.binCapacity
    · rw [dite_eq_right hx, dite_eq_left hroom]
    · rw [dite_eq_right hx, dite_eq_right hroom]

/-- After inserting `x`, a key is stored exactly when it is `x` or was stored before. -/
theorem mem_insert_iff (T : Table U) (x y : U) : (T.insert x).Mem y ↔ y = x ∨ T.Mem y := by
  by_cases hx : T.Mem x
  · rw [insert_of_mem hx]
    constructor
    · exact Or.inr
    · rintro (rfl | h)
      · exact hx
      · exact h
  · by_cases hroom : (T.frontYard (T.hash x)).card < T.binCapacity
    · rw [Table.insert]
      simp only [hx, hroom, ↓reduceDIte]
      simp only [Mem]
      by_cases hh : T.hash y = T.hash x
      · rw [hh, Function.update_self, Finset.mem_insert]
        exact or_assoc
      · rw [Function.update_of_ne hh]
        constructor
        · exact Or.inr
        · rintro (rfl | h)
          · exact absurd rfl hh
          · exact h
    · rw [Table.insert]
      simp only [hx, hroom, ↓reduceDIte]
      simp only [Mem, Finset.mem_insert]
      exact or_left_comm

/-- After inserting a key `x`, the back yard is unchanged when `x` was already stored or its bin
had room, and otherwise it gains `x`. So a new key goes to the back yard exactly when its bin is
full. -/
theorem backYard_insert (T : Table U) (x : U) :
    (T.insert x).backYard =
      if T.Mem x ∨ (T.frontYard (T.hash x)).card < T.binCapacity then T.backYard
      else Insert.insert x T.backYard := by
  rw [Table.insert]
  by_cases hx : T.Mem x
  · simp only [hx, ↓reduceDIte, true_or, ↓reduceIte]
  · by_cases hroom : (T.frontYard (T.hash x)).card < T.binCapacity
    · simp only [hx, hroom, ↓reduceDIte, or_true, ↓reduceIte]
    · simp only [hx, hroom, ↓reduceDIte, or_self, ↓reduceIte]

/-- After inserting a key `x`, a key `y` is in its bin exactly when it was in its bin before, or
`y` is `x`, `x` was not stored and the bin of `x` had room. -/
theorem mem_frontYard_insert_iff (T : Table U) (x y : U) :
    y ∈ (T.insert x).frontYard ((T.insert x).hash y) ↔
      y ∈ T.frontYard (T.hash y) ∨
        (y = x ∧ ¬ T.Mem x ∧ (T.frontYard (T.hash x)).card < T.binCapacity) := by
  by_cases hx : T.Mem x
  · rw [Table.insert, dite_eq_left hx]
    simp only [hx, not_true_eq_false, false_and, and_false, or_false]
  · by_cases hroom : (T.frontYard (T.hash x)).card < T.binCapacity
    · rw [Table.insert, dite_eq_right hx, dite_eq_left hroom]
      simp only [hx, hroom, not_false_eq_true, and_self, and_true]
      by_cases hh : T.hash y = T.hash x
      · rw [hh, Function.update_self, Finset.mem_insert, or_comm]
      · rw [Function.update_of_ne hh]
        constructor
        · exact Or.inl
        · rintro (h | rfl)
          · exact h
          · exact absurd rfl hh
    · rw [Table.insert, dite_eq_right hx, dite_eq_right hroom]
      simp only [hroom, and_false, or_false]

/-- Deletion keeps the number of bins. -/
theorem numBins_erase (T : Table U) (x : U) : (T.erase x).numBins = T.numBins := by
  rw [Table.erase]

/-- Deletion keeps the bin capacity. -/
theorem binCapacity_erase (T : Table U) (x : U) : (T.erase x).binCapacity = T.binCapacity := by
  rw [Table.erase]

/-- Deletion keeps the bin of every key. -/
theorem val_hash_erase (T : Table U) (x y : U) : ((T.erase x).hash y : ℕ) = T.hash y := by
  rw [Table.erase]

/-- After deleting `x`, a key is stored exactly when it is not `x` and was stored before. -/
theorem mem_erase_iff (T : Table U) (x y : U) : (T.erase x).Mem y ↔ y ≠ x ∧ T.Mem y := by
  simp only [Mem, Table.erase, Finset.mem_erase]
  exact and_or_left.symm

/-- Deletion removes the deleted key from the back yard and keeps every other key there. -/
theorem backYard_erase (T : Table U) (x : U) : (T.erase x).backYard = T.backYard.erase x := by
  simp only [Table.erase]

/-- After deleting `x`, a key is in its bin exactly when it is not `x` and was in its bin. -/
theorem mem_frontYard_erase_iff (T : Table U) (x y : U) :
    y ∈ (T.erase x).frontYard ((T.erase x).hash y) ↔ y ≠ x ∧ y ∈ T.frontYard (T.hash y) := by
  rw [Table.erase]
  simp only [Finset.mem_erase]

end Lemmas

end Table

end Cslib.Algorithms.Lean.FrontYardBackYard
