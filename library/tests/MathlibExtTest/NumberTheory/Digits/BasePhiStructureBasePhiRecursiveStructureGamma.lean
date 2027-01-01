/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiRecursiveStructureGamma

/-!
# Tests for the recursive structure of the negative parts of base phi expansions

Concrete instances of `MetaMathlibExt.basePhi_recursive_structure_gamma`. For `n = 2` the
numbers `5` and `6` form the Lucas interval `[L₃ + 1, L₄ - 1]`, and adding `L₄ = 7` to `5` gives
`12`; for `n = 1` the number `2` forms `[L₁ + 1, L₂ - 1]`, adding `L₂ = 3` to it gives `5`, the
numbers `3` and `4` form `[L₂, L₃]`, and adding `L₄ = 7` to `3` gives `10`.
-/

namespace MathlibExtTest.NumberTheory.Digits.BasePhiStructureBasePhiRecursiveStructureGamma

open MetaMathlibExt

/-- Part (A)(a) for `n = 2` and `M = 5`: the negative positions of the expansion of `12` are
`-3`, `-6` and the positions of the expansion of `5` in `[-2, -1]`. -/
example (T S : Finset ℤ) (hT : IsBasePhiExpansion 5 T) (hS : IsBasePhiExpansion 12 S) :
    S.filter (· < 0) = insert (-3) (insert (-6) (T.filter (fun i => -2 ≤ i ∧ i < 0))) := by
  have h := (basePhi_recursive_structure_gamma 2 (by norm_num) 5 T S hT).1 (by decide)
    (by simpa [lucasNumber] using hS)
  simpa using h

/-- Part (A)(a) for `n = 1` and `M = 2`, with the expansion `10 · 01` of `2` (digits `1` at
positions `1` and `-2`): the negative positions of the expansion of `5` are `-1` and `-4`. -/
example (S : Finset ℤ) (hS : IsBasePhiExpansion 5 S) : S.filter (· < 0) = {-1, -4} := by
  have hT : IsBasePhiExpansion 2 {1, -2} :=
    ⟨isBergmanExpansion_one_neg_two, by rw [basePhiValue_one_neg_two]; norm_num⟩
  have h := (basePhi_recursive_structure_gamma 1 le_rfl 2 {1, -2} S hT).1 (by decide)
    (by simpa [lucasNumber] using hS)
  rw [h]
  decide

/-- Part (B)(c) for `n = 1` and `M = 3`: whatever the expansion of `3`, the negative positions of
the expansion of `10` are exactly `-2` and `-4`. -/
example (T S : Finset ℤ) (hT : IsBasePhiExpansion 3 T) (hS : IsBasePhiExpansion 10 S) :
    S.filter (· < 0) = {-2, -4} := by
  have h := (basePhi_recursive_structure_gamma 1 le_rfl 3 T S hT).2.2.2.2.2 (by decide)
    (by simpa [lucasNumber] using hS)
  rw [h]
  ext i
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_singleton]
  push_cast
  omega

end MathlibExtTest.NumberTheory.Digits.BasePhiStructureBasePhiRecursiveStructureGamma
