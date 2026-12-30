/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Computability.SuperPrSparse

/-! # Tests for super pr-sparse sets

The examples probe two conditions of the definition: a primitive recursive set is never super
pr-sparse, and a function that grows by one step or by a factor of two at each argument is too
slow for the growth condition.
-/

namespace MathlibExtTest.Computability.SuperPrSparse

open MetaMathlibExt

-- The empty set is primitive recursive, so it is not super pr-sparse.
example : ¬ IsSuperPrSparse (∅ : Set ℕ) := by
  rw [isSuperPrSparse_iff]
  rintro ⟨f, hf⟩
  rw [isSuperPrSparseVia_iff] at hf
  refine hf.2.2.2.1 ?_
  exact (Primrec.primrecPred (p := fun _ : ℕ ↦ False) (by simpa using Primrec.const false)).of_eq
    fun _ ↦ by simp

-- The identity is too slow: the successor function `p` has `p (f n) = f (n + 1)`.
example (A : Set ℕ) : ¬ IsSuperPrSparseVia A id := by
  rw [isSuperPrSparseVia_iff]
  rintro ⟨-, -, -, -, -, -, hgrow⟩
  obtain ⟨n₀, hn₀⟩ := hgrow Nat.succ Primrec.succ
  exact lt_irrefl _ (hn₀ n₀ le_rfl)

-- Doubling is too slow as well: `p x = 2 x` has `p (f n) = f (n + 1)` for `f n = 2 ^ n`.
example (A : Set ℕ) : ¬ IsSuperPrSparseVia A (fun n ↦ 2 ^ n) := by
  rw [isSuperPrSparseVia_iff]
  rintro ⟨-, -, -, -, -, -, hgrow⟩
  obtain ⟨n₀, hn₀⟩ := hgrow (fun x ↦ 2 * x) Primrec.nat_double
  have h := hn₀ n₀ le_rfl
  rw [pow_succ] at h
  omega

end MathlibExtTest.Computability.SuperPrSparse
