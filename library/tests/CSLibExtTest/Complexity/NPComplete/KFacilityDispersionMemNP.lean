/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.KFacilityDispersionMemNP
import CSLibExt.Computability.Complexity.CookLevin.SATComplete

/-!
# K-FACILITY DISPERSION NP membership tests

The tests use two instances on the path metric `0 - 1 - 2` with `k = 2`: a bit string for `K = 2`
in which `k` and `K` are written as the noncanonical payload `(false)`, which is a yes-instance, and
the encoding of `K = 3`, which is a no-instance. With the Cook–Levin theorem,
`kFacilityDispersion_mem_NP` gives a polynomial-time map to bit strings that SAT accepts on the
first and rejects on the second.
-/

namespace CSLibExtTest.Complexity.NPComplete.KFacilityDispersionMemNP

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.KFacilityDispersion
open MetaMathlibExt.Complexity.NPComplete.KCenter (KCenterInstance)
open MetaMathlibExt.Complexity.NPComplete.MetricKCenter (distance)

-- The metric and the bounds `K = 2` and `K = 3` are those of the examples of
-- `CSLibExtTest.Complexity.NPComplete.KFacilityDispersionDefs`.
/-- The path metric `0 - 1 - 2` with `k = 2` and the bound `K`. -/
private def pathWith (K : ℕ) : KCenterInstance := ([[0, 1, 2], [1, 0, 1], [2, 1, 0]], 2, K)

/-- A bit string for `pathWith 2` in which `k = 2` and `K = 2` are written as the payload
`(false)` instead of the canonical `(false, true)`. -/
private def pathRaw : List Bool :=
  delimit (bitEncode (pathWith 2).1) ++ (delimit [false] ++ [false])

/-- `pathRaw` is a yes-instance. -/
private theorem pathRaw_yes : kFacilityDispersionDec pathRaw = true := by
  have hd : bitDecode (α := KCenterInstance) pathRaw = some (pathWith 2) := by decide
  have h : WellFormed (pathWith 2) ∧ KFacilityDispersionFeasible (pathWith 2) := by
    unfold pathWith WellFormed MetricKCenter.WellFormed KCenter.WellFormed
      KFacilityDispersionFeasible distance
    decide
  simp only [kFacilityDispersionDec, hd, decide_eq_true_eq]
  exact h

/-- The encoding of `pathWith 3` is a no-instance. -/
private theorem far_no : kFacilityDispersionDec (bitEncode (pathWith 3)) = false := by
  have h : ¬KFacilityDispersionFeasible (pathWith 3) := by
    unfold pathWith KFacilityDispersionFeasible distance
    decide
  simp only [kFacilityDispersionDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h' => h h'.2

/-- With the Cook–Levin theorem, `kFacilityDispersion_mem_NP` gives a polynomial-time map to bit
strings that SAT accepts on `pathRaw` and rejects on the encoding of `pathWith 3`. -/
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    Cslib.CookLevin.satDec (f pathRaw) = true ∧
      Cslib.CookLevin.satDec (f (bitEncode (pathWith 3))) = false := by
  obtain ⟨f, hf, hred⟩ :=
    MetaMathlibExt.cook_levin_SAT_np_complete.2 _ kFacilityDispersion_mem_NP
  exact ⟨f, hf, (hred _).symm.trans pathRaw_yes, (hred _).symm.trans far_no⟩

end CSLibExtTest.Complexity.NPComplete.KFacilityDispersionMemNP
