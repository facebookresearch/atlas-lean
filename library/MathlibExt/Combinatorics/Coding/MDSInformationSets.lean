/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.Hamming
import Mathlib.Data.Fintype.EquivFin

/-!
# Information sets of maximum distance separable codes

Reference: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
§5.3, Proposition 5.3.3.
-/

public section

namespace MathlibExt.Combinatorics.Coding

open Finset

/-- **Every $k$ coordinates of an MDS code are an information set.** Let $C$ be a code of length
$n$ over a finite alphabet of size $q$, with $q^k$ words and minimum Hamming distance
$\max\{n-k,0\}+1$.
For every set $S$ of $k$ coordinates, restriction to $S$ is a bijection from $C$ to all words
on $S$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
draft dated August 26, 2025, Proposition 5.3.3. -/
theorem mds_bijective_restrict {α : Type*} [Fintype α] [DecidableEq α] {n k : ℕ}
    (C : Finset (Fin n → α)) (hsize : C.card = Fintype.card α ^ k)
    (hdist : IsLeast {d : ℕ | ∃ x y : C, x ≠ y ∧ hammingDist x.val y.val = d} (n - k + 1))
    (S : Finset (Fin n)) (hS : S.card = k) :
    Function.Bijective (fun (x : C) (i : S) ↦ x.val i) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [hsize, hS]⟩
  intro x y h
  by_contra hne
  have hm : n - k + 1 ≤ hammingDist x.val y.val := hdist.2 ⟨x, y, hne, rfl⟩
  have hh : hammingDist x.val y.val ≤ Sᶜ.card := by
    apply card_le_card
    intro i hi
    exact mem_compl.mpr fun hin ↦ (mem_filter.mp hi).2 (congrFun h ⟨i, hin⟩)
  rw [card_compl, Fintype.card_fin, hS] at hh
  omega

end MathlibExt.Combinatorics.Coding
