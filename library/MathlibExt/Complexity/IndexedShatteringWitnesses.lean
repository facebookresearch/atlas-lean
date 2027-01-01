/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.MachineLearning.PACLearning.VCDimension
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! # Shattering certificates for indexed incidence tables -/

@[expose] public section
namespace IndexedShattering

open Cslib.MachineLearning.PACLearning (SetShatters)

/-- **Shattering by rows of a Boolean incidence table.**
The row $i$ includes a point when its incidence bit is one. Every subcollection of the
finite selected set must be exactly the restriction of some row to that set. Outside points
are unconstrained and the witnessing row may depend on the subcollection.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 5 exercises, Exercise 11(a), p. 100,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the shattering condition in the
exercise, written for an incidence function. -/
private theorem setShatters_range_iff {I U : Type*} (C : I → U → Bool) (S : Finset U) :
    SetShatters (Set.range C) (S : Set U) ↔
      ∀ T : Finset U, T ⊆ S → ∃ i, ∀ x ∈ S, C i x = true ↔ x ∈ T := by
  classical
  constructor
  · intro h T hT
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := h (T : Set U) (Finset.coe_subset.mpr hT)
    refine ⟨i, fun x hx => ?_⟩
    change C i x = true ↔ x ∈ (T : Set U)
    rw [← hi]
    exact (and_iff_left hx).symm
  · intro h T hT
    let t := S.filter (· ∈ T)
    obtain ⟨i, hi⟩ := h t (Finset.filter_subset _ _)
    refine ⟨C i, Set.mem_range_self i, ?_⟩
    ext x
    change (C i x = true ∧ x ∈ S) ↔ x ∈ T
    exact ⟨fun ⟨hc, hx⟩ => (Finset.mem_filter.mp ((hi x hx).mp hc)).2,
      fun hx => ⟨(hi x (hT hx)).mpr (Finset.mem_filter.mpr ⟨hT hx, hx⟩), hT hx⟩⟩

/-- **Ordered witnesses for shattering.**
A shattered $k$-point set exists exactly when one can name $k$ distinct points such that
for each $k$-bit string a single row agrees at all named points. The incidence function `C` is
arbitrary; it may, for instance, be the function a Boolean circuit computes on (row, point)
inputs.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 5 exercises, Exercise 11(a), p. 100,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This verifies the
existential–universal–existential predicate underlying part (a). -/
theorem witnesses {I U : Type*} (C : I → U → Bool) (k : Nat) :
    (∃ S : Finset U, S.card = k ∧ SetShatters (Set.range C) (S : Set U)) ↔
    ∃ p : Fin k ↪ U, ∀ mask : Fin k → Bool, ∃ i, ∀ j, C i (p j) = mask j := by
  classical
  constructor
  · rintro ⟨S,card,h⟩
    let e : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simpa using card)).symm
    let p := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
    refine ⟨p,?_⟩; intro mask
    let T := (Finset.univ.filter (fun j => mask j = true)).map p
    have sub : T ⊆ S := by
      intro x hx; obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hx; exact (e j).property
    obtain ⟨i,hi⟩ := (setShatters_range_iff C S).mp h T sub
    refine ⟨i,fun j => Bool.eq_iff_iff.mpr ?_⟩
    simpa [T] using hi (p j) (e j).property
  · rintro ⟨p,h⟩; let S := Finset.univ.map p; refine ⟨S,by simp [S],?_⟩
    apply (setShatters_range_iff C S).mpr
    intro T _; obtain ⟨i,hi⟩ := h (fun j => decide (p j ∈ T))
    refine ⟨i,?_⟩; intro x hx; obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hx
    rw [hi]; simp

/-- **Distinct patterns on a shattered tuple need distinct row witnesses.**
Fix an injective tuple of $k$ points. If every bit pattern has a matching row, the patterns
embed in the row index type. For finitely many rows their number is therefore at least
$2^k$. This counts indices, including possible redundant rows, so duplicates cannot help.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 5 exercises, Exercise 11(a), p. 100,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This witness-cardinality consequence is
deduced here from the definition. -/
theorem row_bound {I U : Type*} [Fintype I] {k : Nat} (C : I → U → Bool) (p : Fin k ↪ U)
    (h : ∀ mask : Fin k → Bool, ∃ i, ∀ j, C i (p j) = mask j) : 2^k ≤ Fintype.card I := by
  classical
  choose row eq using h
  have inj : Function.Injective row := by
    intro a b same; funext j; rw [←eq a j,←eq b j,same]
  simpa using Fintype.card_le_of_injective row inj

end IndexedShattering
