/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MultipleZeta.OOZDuality

open MetaMathlibExt

-- The only binomial coefficient for the index (1) is 1. In particular, −2 times this
-- basis vector lies in the admissible subspace and is its own preimage under V.
example :
    (Finsupp.single [1] (-2) : List ℕ →₀ ℚ) ∈
        Finsupp.supported ℚ ℚ {w : List ℕ | ∀ a ∈ w.head?, 1 ≤ a} ∧
      Finsupp.linearCombination ℚ oozToSZ (Finsupp.single [1] (-2)) = Finsupp.single [1] (-2) := by
  refine ⟨Finsupp.single_mem_supported ℚ _ (by simp), ?_⟩
  simp [Finsupp.linearCombination_single, oozToSZ_one]

-- A client of the bijection: this admissible preimage is unique.
example (x : List ℕ →₀ ℚ)
    (hx : x ∈ Finsupp.supported ℚ ℚ {w : List ℕ | ∀ a ∈ w.head?, 1 ≤ a})
    (h : Finsupp.linearCombination ℚ oozToSZ x = Finsupp.single [1] (-2)) :
    x = Finsupp.single [1] (-2) := by
  apply bijOn_linearCombination_oozToSZ.injOn hx (Finsupp.single_mem_supported ℚ _ (by simp))
  simpa [Finsupp.linearCombination_single, oozToSZ_one] using h
