/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.CombinatorialClass
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.Set.Finite.List
import Mathlib.Logic.Equiv.List
import Mathlib.Order.Interval.Finset.Nat

/-! # Sequences of objects of a combinatorial class -/

@[expose] public section

open MetaMathlibExt Set

namespace WeightedLists

variable (X : CombinatorialClass)

/-- The total size of a finite list of objects of $X$ is the sum of their sizes, counting
repeated entries separately and taking the empty sum to be zero.

Source: [Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics* (1st ed., §I.2.1,
pp. 25–26)][flajolet2009analytic] (not read; unverified). -/
def total (l : List X.Obj) : ℕ := (l.map X.size).sum

/-- For a combinatorial class with positive object sizes and any natural number $n$, only
finitely many ordered lists have total size $n$. This uses `Set.Finite.preimage'` for the
finite set of objects of size at most $n$ and `List.finite_length_le` for lists over it. -/
lemma finite_lists_of_total_eq (hp : ∀ x, 0 < X.size x) (n : ℕ) :
    {l : List X.Obj | total X l = n}.Finite := by
  let B := X.size ⁻¹' Iic n
  have : Finite B := (finite_Iic n).preimage' (f := X.size) fun k _ ↦ X.finite_layer k
  apply ((List.finite_length_le B n).image (List.map Subtype.val)).subset
  intro l hl
  change (l.map X.size).sum = n at hl
  have hB (x : X.Obj) (hx : x ∈ l) : x ∈ B := by
    change X.size x ≤ n
    rw [← hl]
    exact List.le_sum_of_mem (List.mem_map_of_mem hx)
  refine ⟨l.attachWith (· ∈ B) hB, ?_, List.attachWith_map_subtype_val hB⟩
  have hlen := List.length_le_sum_of_one_le (l.map X.size) fun k hk ↦ by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hk
    exact hp x
  simpa only [mem_ofPred_eq, List.length_attachWith, List.length_map, hl] using hlen

/-- **Sequence construction for unlabelled classes.** If every object of $X$ has positive
size, take all finite ordered lists of its objects, including the empty list and allowing
repetitions. The size is the sum of the entries' sizes. Positivity bounds the list length
by its size, so each layer is finite even if $X$ has infinitely many objects.

Source: [Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics* (1st ed., §I.2.1,
pp. 25–26)][flajolet2009analytic] (not read; unverified). -/
def seq (hp : ∀ x, 0 < X.size x) : CombinatorialClass where
  Obj := List X.Obj
  countable_obj := by
    have := X.countable_obj
    exact List.countable
  size := total X
  finite_layer := finite_lists_of_total_eq X hp

/-- With positive object sizes, list size sums the mapped sizes. The empty list has size
zero, prepending an object adds its size by `List.sum_cons`, and two copies have twice
its size. Only the empty list has size zero. -/
lemma rules (hp : ∀ x, 0 < X.size x) :
    (∀ l : List X.Obj, (seq X hp).size l = (l.map X.size).sum) ∧
    (seq X hp).size [] = 0 ∧
    (∀ x l, (seq X hp).size (x :: l) = X.size x + (seq X hp).size l) ∧
    (∀ x, (seq X hp).size [x, x] = 2 * X.size x) ∧
    (∀ l : List X.Obj, (seq X hp).size l = 0 ↔ l = []) := by
  refine ⟨fun _ ↦ rfl, rfl, fun _ _ ↦ rfl, ?_, ?_⟩
  · intro x
    simp [seq, total, Nat.two_mul]
  · intro l
    cases l with
    | nil => simp [seq, total]
    | cons x l => simp [seq, total, (hp x).ne']

end WeightedLists
