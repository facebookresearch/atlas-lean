/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.FerrersTreeProduct
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open SimpleGraph Finset Polynomial
open MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted (IsSpanningTree numSpanningTrees)

-- Row lengths 4, 3, 2. The four column heights are 3, 3, 2, 1.
private def board : Finset (Fin 3 × Fin 4) := univ.filter (fun e => e.1.val + e.2.val < 4)
private abbrev G := edgeBoardGraph board
private lemma nested : ∀ u v : Fin 3, (∀ w, (u, w) ∈ board → (v, w) ∈ board) ∨
    (∀ w, (v, w) ∈ board → (u, w) ∈ board) := by decide +kernel
private lemma topRow : ∀ j, (0, j) ∈ board := by decide +kernel
private lemma firstCol : ∀ i, (i, 0) ∈ board := by decide +kernel

example : numSpanningTrees G = 36 := by
  have count := ferrers_numSpanningTrees board nested
  change 3 * 4 * numSpanningTrees G = _ at count
  have value : (∏ i : Fin 3, (univ.filter (fun j : Fin 4 => (i, j) ∈ board)).card) *
      (∏ j : Fin 4, (univ.filter (fun i : Fin 3 => (i, j) ∈ board)).card) = 432 := by decide +kernel
  rw [value] at count; omega

-- Even though the total column weight is zero, the enumerator is not: -108
-- over the integers and 4 over Z/8Z, where division by the part sum is impossible.
private def label (R : Type*) [CommRing R] : Fin 3 ⊕ Fin 4 → R :=
  Sum.elim (fun _ => 1) (fun j => if j = 3 then -3 else 1)

example : (∑ j : Fin 4, label ℤ (.inr j)) = 0 ∧
    G.vertexTreeEnumerator (label ℤ) = -108 ∧ G.vertexTreeEnumerator (label (ZMod 8)) = 4 := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · rw [ferrers_tree_factorization board nested 0 0 topRow firstCol]; decide +kernel
  · rw [ferrers_tree_factorization board nested 0 0 topRow firstCol]; decide +kernel

-- The distribution at row 1 has 12 leaf trees, 18 degree-two trees, and 6
-- degree-three trees, accounting for all 36. Extract actual coefficients, not
-- merely the value of the generating polynomial at 1.
open Classical in
private lemma marked (k : ℕ) :
    Nat.card {T : {T : G.Subgraph // IsSpanningTree T} // T.val.spanningCoe.degree (.inl 1) = k} =
      (6 * X^3 + 18 * X^2 + 12 * X : Polynomial ℕ).coeff k := by
  have eq := ferrers_row_degree_count board nested 0 1 0 topRow firstCol k
  dsimp only at eq; rw [eq]; apply congrArg (fun q : Polynomial ℕ => q.coeff k)
  have rows : (univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have cols : (univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
  let rd (i : Fin 3) := (univ.filter (fun j : Fin 4 => (i, j) ∈ board)).card
  let cd (j : Fin 4) := (univ.filter (fun i : Fin 3 => (i, j) ∈ board)).card
  change X * (∏ i ∈ univ.erase (0 : Fin 3), (rd i : Polynomial ℕ)) *
    (∏ j ∈ univ.erase (0 : Fin 4), if (1, j) ∈ board then X + ((cd j - 1 : ℕ) : Polynomial ℕ)
      else (cd j : Polynomial ℕ)) = _
  rw [rows, cols]
  norm_num [show rd 1 = 3 by decide, show rd 2 = 2 by decide, show cd 1 = 3 by decide,
    show cd 2 = 2 by decide, show cd 3 = 1 by decide,
    show ((1, 1) : Fin 3 × Fin 4) ∈ board by decide,
    show ((1, 2) : Fin 3 × Fin 4) ∈ board by decide,
    show ((1, 3) : Fin 3 × Fin 4) ∉ board by decide]
  ring

open Classical in
example : let count (k : ℕ) := Nat.card {T : {T : G.Subgraph // IsSpanningTree T} //
      T.val.spanningCoe.degree (.inl 1) = k}
    count 1 = 12 ∧ count 2 = 18 ∧ count 3 = 6 := by
  dsimp only; rw [marked, marked, marked]
  norm_num [show (6 : Polynomial ℕ) = C 6 from rfl, show (18 : Polynomial ℕ) = C 18 from rfl,
    show (12 : Polynomial ℕ) = C 12 from rfl, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X]

-- Isolates do not violate nestedness but force zero trees; without nestedness
-- the equality can fail even when all vertices have degree two (the six-cycle).
private def isolated : Finset (Fin 4 × Fin 4) :=
  univ.filter (fun e => e.1.val < 3 ∧ e.1.val + e.2.val < 4)
private def six : Finset (Fin 3 × Fin 3) := univ.filter (fun e => e.1 ≠ e.2)
example : numSpanningTrees (edgeBoardGraph isolated) = 0 ∧
    ¬(∀ u v : Fin 3, (∀ w, (u, w) ∈ six → (v, w) ∈ six) ∨ (∀ w, (v, w) ∈ six → (u, w) ∈ six)) ∧
    3 * 3 * numSpanningTrees (edgeBoardGraph six) ≠ (2 : ℕ)^6 := by
  refine ⟨?_, by decide +kernel, by omega⟩
  have eq := ferrers_numSpanningTrees isolated (by decide +kernel)
  have value : (∏ i : Fin 4, (univ.filter (fun j : Fin 4 => (i, j) ∈ isolated)).card) = 0 := by
    decide
  rw [value, zero_mul] at eq; simpa using eq
