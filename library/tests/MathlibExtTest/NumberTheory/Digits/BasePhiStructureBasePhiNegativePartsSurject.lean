/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiNegativePartsSurject

/-!
# Tests for the negative parts of base phi expansions

Concrete instances of `MetaMathlibExt.basePhi_negative_parts_surject`: the words `01` and `1001`
(digits `1` at position `-2`, and at positions `-1` and `-4`) are negative parts of base phi
expansions. The first is the negative part of the expansion `10 · 01` of `2`.
-/

namespace MathlibExtTest.NumberTheory.Digits.BasePhiStructureBasePhiNegativePartsSurject

open MetaMathlibExt

/-- The word `01` of length `2` is a negative part, by the theorem at `n = 1`. -/
example : ∃ N S, IsBasePhiExpansion N S ∧ S.filter (· < 0) = ({-2} : Finset ℤ) :=
  basePhi_negative_parts_surject 1 le_rfl {-2} (by decide) (by decide)
    (fun i hi hi1 => by simp only [Finset.mem_singleton] at hi hi1; omega)

/-- A witness for the word `01`: the expansion `10 · 01` of `2`, with digits `1` at positions `1`
and `-2`, has negative part `{-2}`. -/
example : IsBasePhiExpansion 2 {1, -2} ∧ ({1, -2} : Finset ℤ).filter (· < 0) = {-2} :=
  ⟨⟨isBergmanExpansion_one_neg_two, by rw [basePhiValue_one_neg_two]; norm_num⟩, by decide⟩

/-- The word `1001` of length `4` is a negative part, by the theorem at `n = 2`. -/
example : ∃ N S, IsBasePhiExpansion N S ∧ S.filter (· < 0) = ({-1, -4} : Finset ℤ) :=
  basePhi_negative_parts_surject 2 (by norm_num) {-1, -4} (by decide) (by decide)
    (fun i hi hi1 => by simp only [Finset.mem_insert, Finset.mem_singleton] at hi hi1; omega)

end MathlibExtTest.NumberTheory.Digits.BasePhiStructureBasePhiNegativePartsSurject
