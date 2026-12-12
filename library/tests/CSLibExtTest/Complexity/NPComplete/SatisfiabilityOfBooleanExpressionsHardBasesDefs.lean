/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SatisfiabilityOfBooleanExpressionsHardBasesDefs

namespace MetaMathlibExt.Complexity.NPComplete.SatisfiabilityOfBooleanExpressionsHardBases

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open SatisfiabilityOfBooleanExpressions (BoolExpr connective parse
  SatisfiabilityOfBooleanExpressionsInstance SatisfiabilityOfBooleanExpressionsFeasible)

/-- The fixed set: the single connective `x ∧ ¬y`, code `4` (true only at `(p, q) = (1, 0)`). -/
private abbrev B : List ℕ := [4]

/-- The encoding of an instance, with the instance type fixed for elaboration. -/
private abbrev enc (i : SatisfiabilityOfBooleanExpressionsInstance) : List Bool := bitEncode i

private theorem accepts_encoding (i : SatisfiabilityOfBooleanExpressionsInstance) :
    satisfiabilityOfBooleanExpressionsHardBasesDec B (bitEncode i) = true ↔
      WellFormed B i ∧ SatisfiabilityOfBooleanExpressionsFeasible i := by
  simp [satisfiabilityOfBooleanExpressionsHardBasesDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : SatisfiabilityOfBooleanExpressionsInstance)
    (h : ¬ WellFormed B i) : satisfiabilityOfBooleanExpressionsHardBasesDec B (bitEncode i) =
      false := by
  simp [satisfiabilityOfBooleanExpressionsHardBasesDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : satisfiabilityOfBooleanExpressionsHardBasesDec B [true] = false := by
  have h : bitDecode (α := SatisfiabilityOfBooleanExpressionsInstance) [true] = none := rfl
  simp [satisfiabilityOfBooleanExpressionsHardBasesDec, h]

/-- The set `{4}` expresses `x ∧ ¬y` by the expression `u₀ 4 u₁` itself. -/
example : ExpressesAndNot B :=
  ⟨[(0, 0), (0, 1), (1, 4)], by unfold SatisfiabilityOfBooleanExpressions.WellFormed; decide, _,
    rfl, fun σ => by
      simp only [BoolExpr.eval]
      cases σ 0 <;> cases σ 1 <;> decide⟩

/-- `u₀ ∧ ¬u₁` is satisfied by `u₀ = true`, `u₁ = false`. -/
example :
    satisfiabilityOfBooleanExpressionsHardBasesDec B (enc (2, [4], [(0, 0), (0, 1), (1, 4)])) =
      true :=
  (accepts_encoding _).2 ⟨⟨by unfold SatisfiabilityOfBooleanExpressions.WellFormed; decide,
    by decide⟩, _, rfl, fun x => x == 0, by decide⟩

/-- A well-formed expression using `∧` (code `8`), which is not in `B`, is rejected. -/
example :
    satisfiabilityOfBooleanExpressionsHardBasesDec B (enc (2, [8], [(0, 0), (0, 1), (1, 8)])) =
      false :=
  rejects_malformed _ fun h => absurd h.2 (by decide)

end MetaMathlibExt.Complexity.NPComplete.SatisfiabilityOfBooleanExpressionsHardBases
