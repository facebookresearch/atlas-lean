/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ZeroOneILPDefs

namespace MetaMathlibExt.Complexity.NPComplete.ZeroOneILP

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : ZeroOneILPInstance) :
    zeroOneILPDec (bitEncode i) = true ↔ WellFormed i ∧ ZeroOneILPFeasible i := by
  simp [zeroOneILPDec, bitDecode_bitEncode]

/-- The constraint `-x₀ ≤ -1` forces `x₀ = 1`: accepted with `x = [true]`. -/
example : zeroOneILPDec (bitEncode ((1, [[(0, 1)]], [(0, 1)]) : ZeroOneILPInstance)) = true := by
  have hw : WellFormed ((1, [[(0, 1)]], [(0, 1)]) : ZeroOneILPInstance) := by
    unfold WellFormed; decide
  have hf : ZeroOneILPFeasible (1, [[(0, 1)]], [(0, 1)]) := ⟨[true], rfl, by decide⟩
  simp [zeroOneILPDec, bitDecode_bitEncode, hw, hf]

/-- No `x₀ ∈ {0, 1}` satisfies `x₀ ≤ -1`. -/
private theorem neg_infeasible : ¬ ZeroOneILPFeasible (1, [[(1, 0)]], [(0, 1)]) := by
  rintro ⟨x, hl, h⟩
  have h0 := h 0 (by decide)
  rcases x with _ | ⟨b, _ | ⟨c, x⟩⟩ <;> simp at hl
  cases b <;> simp at h0

/-- The decision problem rejects the well-formed instance `x₀ ≤ -1`. -/
example : WellFormed ((1, [[(1, 0)]], [(0, 1)]) : ZeroOneILPInstance) ∧
    zeroOneILPDec (bitEncode ((1, [[(1, 0)]], [(0, 1)]) : ZeroOneILPInstance)) = false :=
  ⟨by unfold WellFormed; decide, by simp [zeroOneILPDec, bitDecode_bitEncode, neg_infeasible]⟩

/-- A missing right-hand side reads as `0`, so `x₀ ≤ 0` holds at `x₀ = 0`; the instance is
malformed, since every row needs a right-hand side. -/
example : ZeroOneILPFeasible (1, [[(1, 0)]], []) ∧
    ¬ WellFormed ((1, [[(1, 0)]], []) : ZeroOneILPInstance) :=
  ⟨⟨[false], rfl, by decide⟩, by unfold WellFormed; decide⟩

/-- A row with an extra coefficient is malformed, although coefficients past `n` are never
read. -/
example : ZeroOneILPFeasible (1, [[(1, 0), (5, 0)]], [(1, 0)]) ∧
    ¬ WellFormed ((1, [[(1, 0), (5, 0)]], [(1, 0)]) : ZeroOneILPInstance) :=
  ⟨⟨[true], rfl, by decide⟩, by unfold WellFormed; decide⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : zeroOneILPDec [true] = false := by
  have h : bitDecode (α := ZeroOneILPInstance) [true] = none := rfl
  simp [zeroOneILPDec, h]

end MetaMathlibExt.Complexity.NPComplete.ZeroOneILP
