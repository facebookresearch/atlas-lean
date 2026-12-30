/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Even
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Even zero-sum subsets of binary vectors

Any `r + 2` vectors in `(ZMod 2) ^ r` contain a nonempty subset of even size at most `r + 2`
whose sum is zero: the augmented vectors `(x, 1)` live in a space of dimension `r + 1`, so `r + 2`
of them are linearly dependent, and a dependency is a zero-sum subset of even size.

## Main results

* `Finset.exists_even_card_sum_eq_zero_zmod_two`
-/

@[expose] public section

open Finset

namespace Finset

/-- If `S` is a finite set of vectors in `Fin r → ZMod 2` with `r + 2 ≤ #S`, then some nonempty
`T ⊆ S` of even size at most `r + 2` has `∑ x ∈ T, x = 0`. -/
theorem exists_even_card_sum_eq_zero_zmod_two {r : ℕ} (S : Finset (Fin r → ZMod 2))
    (hS : r + 2 ≤ S.card) :
    ∃ T ⊆ S, T.Nonempty ∧ Even T.card ∧ T.card ≤ r + 2 ∧
      ∑ x ∈ T, x = 0 := by
  obtain ⟨S₀, hS₀, hS₀card⟩ := exists_subset_card_eq hS
  obtain ⟨f, hfsmul, hfsum, y, hy, hfy⟩ :=
    Module.exists_nontrivial_relation_sum_zero_of_finrank_succ_lt_card (R := ZMod 2) (t := S₀)
      (by simp [hS₀card])
  have hf : ∀ x ∈ ({x ∈ S₀ | f x ≠ 0} : Finset _), f x = 1 := fun x hx =>
    Fin.eq_one_of_ne_zero (f x) (mem_filter.mp hx).2
  refine ⟨{x ∈ S₀ | f x ≠ 0}, (filter_subset _ _).trans hS₀, ⟨y, mem_filter.mpr ⟨hy, hfy⟩⟩,
    ZMod.natCast_eq_zero_iff_even.mp ?_, (card_filter_le _ _).trans hS₀card.le, ?_⟩
  · rw [cast_card, ← sum_congr rfl hf, sum_filter_ne_zero, hfsum]
  · rw [← hfsmul, ← sum_filter_of_ne fun x _ hx => left_ne_zero_of_smul hx]
    exact sum_congr rfl fun x hx => by rw [hf x hx, one_smul]

end Finset
