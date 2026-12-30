/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.CombinatorialClass
public import Mathlib.Data.Set.Card

/-! # Counting sequences of combinatorial classes -/

@[expose] public section

open MetaMathlibExt Set

namespace LayerCounts

variable (X : CombinatorialClass)

/-- **Counting sequence of a combinatorial class.** At every natural index $j$ the entry is
the number of objects of size $j$, so the zeroth entry counts the objects of size zero.
`MetaMathlibExt.CombinatorialClass.finite_layer` ensures each fiber is finite even when
the whole object type is infinite.

Source: [Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics* (1st ed.,
Definition I.2, p. 16)][flajolet2009analytic] (not read; unverified). -/
noncomputable def counts (j : ℕ) : ℕ := Nat.card {x : X.Obj // X.size x = j}

/-- The count at any index, including zero, is the cardinality of the corresponding fiber
by `Nat.card_coe_set_eq`. It vanishes exactly when that fiber is empty by `Set.ncard_eq_zero`.
Every exact enumeration by a finset gives the same count by `Set.ncard_coe_finset`, and
such an enumeration exists by `Set.Finite.exists_finset`. -/
lemma rules :
    (∀ j, counts X j = (X.size ⁻¹' ({j} : Set ℕ)).ncard) ∧
    counts X 0 = {x | X.size x = 0}.ncard ∧
    (∀ j, counts X j = 0 ↔ ∀ x, X.size x ≠ j) ∧
    (∀ j (S : Finset X.Obj), (∀ x, x ∈ S ↔ X.size x = j) → counts X j = S.card) ∧
    (∀ j, ∃ S : Finset X.Obj, (∀ x, x ∈ S ↔ X.size x = j) ∧ S.card = counts X j) := by
  have finite (j : ℕ) : {x | X.size x = j}.Finite := X.finite_layer j
  have card (j : ℕ) : counts X j = {x | X.size x = j}.ncard :=
    Nat.card_coe_set_eq {x | X.size x = j}
  have count (j : ℕ) (S : Finset X.Obj) (h : ∀ x, x ∈ S ↔ X.size x = j) :
      counts X j = S.card := by
    have hs : {x | X.size x = j} = (S : Set X.Obj) := Set.ext fun x ↦ (h x).symm
    rw [card, hs, Set.ncard_coe_finset]
  refine ⟨card, card 0, ?_, count, ?_⟩
  · intro j
    rw [card, Set.ncard_eq_zero (finite j)]
    exact Set.eq_empty_iff_forall_notMem
  · intro j
    obtain ⟨S, hS⟩ := (finite j).exists_finset
    exact ⟨S, hS, (count j S hS).symm⟩

end LayerCounts
