/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.PNat.Defs
import Mathlib.Data.Nat.Digits.Lemmas

@[expose] public section

namespace Nat

/-- **The number of a string over the indices 1 to N.** For a positive natural number $N$, a word
over $\{1, \ldots, N\}$ is a list of `Fin N`, where `i` denotes the letter of index `i.val + 1`.
The number $[w]$ is zero for the empty word. Prepending a letter of index $d$ to $w$ gives the
number $N[w]+d$. Equivalently, if $d_j$ is the index of the letter at position
$j$ counted from zero, then $[w]=\sum_{j<|w|} d_j N^j$. A number $n$ represents $w$ exactly
when $n=[w]$.

Source: [J. Schöpf, F. Mitterwallner and A. Middeldorp, *Confluence of Logically Constrained
Rewrite Systems Revisited* (Section 3, proof of Theorem 1, p. 301)][schoepf2024confluence]
(not read; unverified). -/
def ofOneBasedDigits (N : ℕ+) (w : List (Fin (N : ℕ))) : ℕ :=
  ofDigits (N : ℕ) (w.map fun i ↦ i.val + 1)

@[simp] theorem ofOneBasedDigits_nil (N : ℕ+) : ofOneBasedDigits N [] = 0 := rfl

@[simp] theorem ofOneBasedDigits_cons (N : ℕ+) (i : Fin (N : ℕ)) (w : List (Fin (N : ℕ))) :
    ofOneBasedDigits N (i :: w) = (N : ℕ) * ofOneBasedDigits N w + (i.val + 1) := by
  exact Nat.add_comm _ _

theorem ofOneBasedDigits_eq_sum_mapIdx (N : ℕ+) (w : List (Fin (N : ℕ))) :
    ofOneBasedDigits N w = (w.mapIdx fun j i ↦ (i.val + 1) * (N : ℕ) ^ j).sum := by
  rw [ofOneBasedDigits, ofDigits_eq_sum_mapIdx]
  apply congrArg List.sum
  apply List.ext_getElem <;> simp

end Nat
