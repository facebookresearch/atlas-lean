/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.CombinatorialClass
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Logic.Equiv.List
import Mathlib.Order.Interval.Finset.Nat

/-! # Finite subsets of a combinatorial class -/

@[expose] public section

open MetaMathlibExt Set

namespace SubsetSizes

variable (X : CombinatorialClass)

/-- **Finite-subset construction for unlabelled classes.** The objects are all finite subsets
of the objects of $X$, including the empty subset. The size of $U$ is the sum of the sizes
of its members, each counted once. Objects of $X$ may have size zero.

Source: [Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics* (1st ed., §I.2.1,
p. 26)][flajolet2009analytic] (not read; unverified). -/
def subsets : CombinatorialClass where
  Obj := Finset X.Obj
  countable_obj := by
    have := X.countable_obj
    exact Finset.countable
  size s := ∑ x ∈ s, X.size x
  finite_layer n := by
    have hB : (X.size ⁻¹' Iic n).Finite :=
      (finite_Iic n).preimage' fun k _ ↦ X.finite_layer k
    change {s : Finset X.Obj | ∑ x ∈ s, X.size x = n}.Finite
    refine hB.finite_subsets.of_injOn (f := fun s : Finset X.Obj ↦ (s : Set X.Obj)) ?_
      Finset.coe_injective.injOn
    intro s hs x hx
    change X.size x ≤ n
    rw [← (show ∑ y ∈ s, X.size y = n from hs)]
    exact Finset.single_le_sum_of_canonicallyOrdered hx

/-- The size of a finite subset is its sum of object sizes. The empty subset has size
zero by `Finset.sum_empty`. By `Finset.sum_eq_zero_iff_of_nonneg`, a subset has size zero
exactly when each of its members has size zero. -/
lemma rules :
    (∀ s : Finset X.Obj, (subsets X).size s = ∑ x ∈ s, X.size x) ∧
    (subsets X).size (∅ : Finset X.Obj) = 0 ∧
    (∀ s : Finset X.Obj, (subsets X).size s = 0 ↔ ∀ x ∈ s, X.size x = 0) := by
  exact ⟨fun _ ↦ rfl, Finset.sum_empty (f := X.size), fun s ↦
    Finset.sum_eq_zero_iff_of_nonneg (f := X.size) (s := s) fun _ _ ↦ Nat.zero_le _⟩

end SubsetSizes
