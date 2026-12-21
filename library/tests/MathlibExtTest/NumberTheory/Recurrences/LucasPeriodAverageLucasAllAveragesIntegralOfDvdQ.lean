/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasAllAveragesIntegralOfDvdQ

/-!
# Tests for integral averages when `n` divides `Q`

Both cases of `lucasAllAveragesIntegral_of_dvd_q` on non-degenerate instances: with
`P = 5`, `Q = 4`, `n = 2` we have `P ≡ 1` modulo `n` (which coincides with `-1`
modulo `2`), with `P = 11`, `Q = 4`, `n = 4` we have `n` even and `P ≡ -1`
(but not `1`) modulo `n`, and with `P = 7`, `Q = 6`, `n = 3` we have `P ≡ 1`
(but not `-1`) modulo the odd `n`; `3` is in the average set for the first two
instances and `5` for the third.

## References

* Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
  Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.10.
-/

namespace MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageLucasAllAveragesIntegralOfDvdQ

private def testParamsA : MetaMathlibExt.LucasSequenceParams := ⟨5, 4, by decide⟩

private theorem memA : 3 ∈ MetaMathlibExt.lucasAverageSet testParamsA := by
  rw [MetaMathlibExt.mem_lucasAverageSet_iff_return_and_dvd_sum]
  refine ⟨by decide, ⟨-1, 1, by decide⟩, by decide, by decide, by decide⟩

example : MetaMathlibExt.lucasAllAveragesIntegral testParamsA 2 ∧
    MetaMathlibExt.lucasAllAveragesIntegral testParamsA (3 * 2) :=
  MetaMathlibExt.lucasAllAveragesIntegral_of_dvd_q testParamsA 3 2 (by decide) memA
    (by decide) (Or.inl (by decide))

private def testParamsB : MetaMathlibExt.LucasSequenceParams := ⟨11, 4, by decide⟩

private theorem memB : 3 ∈ MetaMathlibExt.lucasAverageSet testParamsB := by
  rw [MetaMathlibExt.mem_lucasAverageSet_iff_return_and_dvd_sum]
  refine ⟨by decide, ⟨-1, 1, by decide⟩, by decide, by decide, by decide⟩

example : MetaMathlibExt.lucasAllAveragesIntegral testParamsB 4 ∧
    MetaMathlibExt.lucasAllAveragesIntegral testParamsB (3 * 4) :=
  MetaMathlibExt.lucasAllAveragesIntegral_of_dvd_q testParamsB 3 4 (by decide) memB
    (by decide) (Or.inr ⟨⟨2, rfl⟩, by decide⟩)

private def testParamsC : MetaMathlibExt.LucasSequenceParams := ⟨7, 6, by decide⟩

private theorem memC : 5 ∈ MetaMathlibExt.lucasAverageSet testParamsC := by
  rw [MetaMathlibExt.mem_lucasAverageSet_iff_return_and_dvd_sum]
  refine ⟨by decide, ⟨-1, 1, by decide⟩, by decide, by decide, by decide⟩

example : MetaMathlibExt.lucasAllAveragesIntegral testParamsC 3 ∧
    MetaMathlibExt.lucasAllAveragesIntegral testParamsC (5 * 3) :=
  MetaMathlibExt.lucasAllAveragesIntegral_of_dvd_q testParamsC 5 3 (by decide) memC
    (by decide) (Or.inl (by decide))

end MathlibExtTest.NumberTheory.Recurrences.LucasPeriodAverageLucasAllAveragesIntegralOfDvdQ
