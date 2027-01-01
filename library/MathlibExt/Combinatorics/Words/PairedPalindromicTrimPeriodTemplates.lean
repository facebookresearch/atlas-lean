/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-! # Words with palindromic opposite-end trims -/

@[expose] public section
namespace TrimMirror

/-- **Both equal-length trims are palindromes precisely when one periodic template reflects.**
A word has length $n$ and each operation drops $k>0$ symbols, from opposite ends,
with $2k$ no larger than the word. The first full block of length $2k$ determines
the entire word and has a single reflection constraint modulo that stride. This
includes touching trims and a last block that need not have full length.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
indexed finite words. The two-trim template characterization is local. Proved here. -/
theorem templates {A : Type*} (w : Nat → A) (n k : Nat) (pos : 0 < k) (room : 2 * k ≤ n) :
    let d := 2*k
    ( (∀ i < n-k,w i=w (n-k-1-i)) ∧ (∀ i,k ≤ i → i < n → w i=w (n+k-1-i)) ) ↔
      (∀ i < n,w i=w (i%d)) ∧ (∀ j < d,w j=w ((n+k-1-j)%d)) := by
  intro d; have dp : 0<d := by dsimp [d]; omega
  have residue i (hi : i < n) : (n+k-1-i)%d=(n+k-1-i%d)%d := by
    exact Nat.ModEq.sub (by omega) (by have := Nat.mod_le i d; omega) (Nat.ModEq.refl _)
      (Nat.mod_modEq _ _).symm
  have jump i (h : i < n-k) : n+k-1-i=(n-k-1-i)+d := by dsimp [d]; omega
  constructor
  · rintro ⟨left,right⟩; have step i (h : i+d<n) : w i=w (i+d) := by
      have a := left i (by dsimp [d] at h; omega); have b := right (n-k-1-i)
        (by dsimp [d] at h; omega) (by omega)
      rw [show n+k-1-(n-k-1-i)=i+d by dsimp [d] at h ⊢; omega] at b; exact a.trans b
    have rep i (h : i < n) : w i=w (i%d) := by
      induction i using Nat.strong_induction_on with
      | ind i ih =>
        by_cases small : i<d; · rw [Nat.mod_eq_of_lt small]
        have le := le_of_not_gt small; have e := step (i-d) (by omega)
        rw [Nat.sub_add_cancel le] at e; rw [e.symm,ih (i-d) (by omega) (by omega),
          ←Nat.mod_eq_sub_mod le]
    refine ⟨rep,?_⟩; intro j hj; have jn : j<n := by dsimp [d] at hj; omega
    by_cases small : j<n-k
    · rw [left j small,rep (n-k-1-j) (by omega),jump j small,Nat.add_mod_right]
    · exact (right j (by omega) jn).trans (rep _ (by omega))
  · rintro ⟨rep,mirror⟩; have pair i (h : i < n) : w i=w ((n+k-1-i)%d) :=
      (rep _ h).trans ((mirror _ (Nat.mod_lt _ dp)).trans (congrArg w (residue _ h).symm))
    constructor
    · intro i hi; have e := pair i (by omega); rw [jump i hi,Nat.add_mod_right] at e
      exact e.trans (rep _ (by omega)).symm
    · intro i lo hi; exact (pair i hi).trans (rep _ (by omega)).symm

end TrimMirror
