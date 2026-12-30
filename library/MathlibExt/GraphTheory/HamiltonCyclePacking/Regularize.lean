/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic

/-!
# Degrees in a set of unordered pairs
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

/-- The number of pairs of `E` at `x`. -/
def pairDeg {V : Type*} [DecidableEq V] (E : Finset (Sym2 V)) (x : V) : ℕ :=
  #{e ∈ E | x ∈ e}

/-- Inserting a new non-diagonal pair raises each endpoint degree by one and leaves other degrees
unchanged. -/
theorem pairDeg_insert {V : Type*} [DecidableEq V] {E : Finset (Sym2 V)} {a b : V}
    (h : s(a, b) ∉ E) (hab : a ≠ b) (x : V) :
    pairDeg (insert s(a, b) E) x =
      pairDeg E x + ((if x = a then 1 else 0) + if x = b then 1 else 0) := by
  unfold pairDeg
  rw [filter_insert]
  by_cases h1 : x = a
  · subst h1
    simp [h, hab, Finset.mem_filter]
  · by_cases h2 : x = b
    · subst h2
      simp [h, h1, Finset.mem_filter]
    · simp [h1, h2]

/-- On a finite vertex set, the sum of the degrees of a set of non-diagonal pairs is twice its
size. -/
theorem sum_pairDeg {V : Type*} [Fintype V] [DecidableEq V] {E : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) : ∑ x, pairDeg E x = 2 * #E := by
  induction E using Finset.induction_on with
  | empty => simp [pairDeg]
  | insert e E he ih =>
    induction e with | _ a b
    have hab : a ≠ b := by simpa using hE s(a, b) (mem_insert_self _ _)
    simp only [pairDeg_insert he hab, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    rw [ih fun e h => hE e (mem_insert_of_mem h), card_insert_of_notMem he]
    ring

/-- On a finite vertex set the pair degree equals the number of neighbours, including the vertex
itself if its diagonal pair is present. -/
theorem pairDeg_eq_card_nbrs {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (Sym2 V)) (x : V) :
    pairDeg E x = #{y | s(x, y) ∈ E} := by
  unfold pairDeg
  symm
  refine card_bij (fun y _ => s(x, y)) (by simp) (fun a _ b _ h => Sym2.congr_right.mp h) ?_
  intro e he
  rw [mem_filter] at he
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp he.2
  exact ⟨y, by simpa using he.1, rfl⟩

end MathlibExt.GraphTheory.HamiltonCyclePacking
