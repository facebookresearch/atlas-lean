/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BinPackingFixedBins

/-!
# BIN PACKING with a fixed number of bins: NP membership tests

The tests instantiate the membership for two and three bins, extract the verifier it promises,
and use it on a yes-instance and on a malformed instance.
-/

namespace CSLibExtTest.Complexity.NPComplete.BinPackingFixedBins

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.BinPackingFixedBins

/-- BIN PACKING with two bins belongs to NP. -/
example : binPackingFixedBinsDec 2 ∈ Cslib.Complexity.NP :=
  binPackingFixedBins_mem_NP 2 le_rfl

/-- BIN PACKING with three bins belongs to NP. -/
example : binPackingFixedBinsDec 3 ∈ Cslib.Complexity.NP :=
  binPackingFixedBins_mem_NP 3 (by decide)

/-- Two items of size `2` fit into two bins of capacity `2`. -/
private theorem two_twos :
    binPackingFixedBinsDec 2 (bitEncode (α := BinPackingFixedBinsInstance) ([2, 2], 2)) = true := by
  classical
  rw [binPackingFixedBinsDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, [[2], [2]], rfl, by simp [withBins], ?_⟩
  simp [withBins]

/-- The verifier that membership gives for two bins accepts some certificate of polynomially
bounded length on the yes-instance `([2, 2], 2)`, and none on the malformed instance `([0], 1)`,
whose item of size `0` fits into any bin. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    (∃ w : List Bool,
      w.length ≤ p.eval (bitEncode (α := BinPackingFixedBinsInstance) ([2, 2], 2)).length ∧
        R (bitEncode (α := BinPackingFixedBinsInstance) ([2, 2], 2), w)) ∧
    ∀ w : List Bool,
      w.length ≤ p.eval (bitEncode (α := BinPackingFixedBinsInstance) ([0], 1)).length →
        R (bitEncode (α := BinPackingFixedBinsInstance) ([0], 1), w) = false := by
  obtain ⟨p, R, -, hR⟩ := binPackingFixedBins_mem_NP 2 le_rfl
  refine ⟨p, R, (hR _).mp two_twos, fun w hw => ?_⟩
  have hno : binPackingFixedBinsDec 2
      (bitEncode (α := BinPackingFixedBinsInstance) ([0], 1)) = false := by
    rw [binPackingFixedBinsDec, bitDecode_bitEncode, decide_eq_false_iff_not]
    rintro ⟨hwf, -⟩
    exact absurd (hwf.1 0 (by simp)) (by decide)
  by_contra h
  have := (hR _).mpr ⟨w, hw, by simpa using h⟩
  rw [hno] at this
  exact Bool.false_ne_true this

end CSLibExtTest.Complexity.NPComplete.BinPackingFixedBins
