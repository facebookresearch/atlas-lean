/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PlanarKernelDegreeBounded.Complete
open MetaMathlibExt MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.PlanarKernelDegreeBounded

example : planarKernelDegreeBoundedDec ∈ ComplexityTheory.NP ∧
    ∀ L : ComplexityTheory.DecisionProblem, L ∈ ComplexityTheory.NP →
      Cslib.CookLevin.PolyManyOneRed L planarKernelDegreeBoundedDec :=
  planarKernelDegreeBounded_npComplete

example : planarKernelDegreeBoundedDec
    (fromFormula (BitstringEncoding.bitEncode
      ((0, []) : MonotoneThreeSat.MonotoneThreeSatInstance))) = true := by
  rw [← fromFormula_correct]
  simp [MonotoneThreeSat.monotoneThreeSatDec, BitstringEncoding.bitDecode_bitEncode,
    MonotoneThreeSat.WellFormed, MonotoneThreeSat.MonotoneThreeSatFeasible]

example {x : List Bool}
    (h : BitstringEncoding.bitDecode (α := MonotoneThreeSat.MonotoneThreeSatInstance) x = none) :
    planarKernelDegreeBoundedDec (fromFormula x) = false := by
  rw [← fromFormula_correct]
  simp [MonotoneThreeSat.monotoneThreeSatDec, h]
