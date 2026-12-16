/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IntegerExpressionMembershipDefs

namespace MetaMathlibExt.Complexity.NPComplete.IntegerExpressionMembership

open scoped Pointwise
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : IntegerExpressionMembershipInstance) :
    integerExpressionMembershipDec (bitEncode i) = true ↔
      WellFormed i ∧ IntegerExpressionMembershipFeasible i := by
  simp [integerExpressionMembershipDec, bitDecode_bitEncode]

/-- The instance is a raw token list in prefix order: `1 + 2` is `(2, 0), (0, 1), (0, 2)`. -/
example : (IntExpr.plus (.num 1) (.num 2)).tokens = [(2, 0), (0, 1), (0, 2)] ∧
    (IntExpr.union (.num 1) (.num 2)).tokens = [(1, 0), (0, 1), (0, 2)] := ⟨rfl, rfl⟩

/-- `+` is the sumset: `3 ∈ {1} + {2}`. -/
private theorem sum_feasible :
    IntegerExpressionMembershipFeasible (([(2, 0), (0, 1), (0, 2)], 3) :
      IntegerExpressionMembershipInstance) :=
  ⟨.plus (.num 1) (.num 2), rfl, ⟨1, rfl, 2, rfl, rfl⟩⟩

/-- The decision problem accepts `3` in `1 + 2`. -/
example : integerExpressionMembershipDec (bitEncode (([(2, 0), (0, 1), (0, 2)], 3) :
    IntegerExpressionMembershipInstance)) = true := by
  have hw : WellFormed (([(2, 0), (0, 1), (0, 2)], 3) : IntegerExpressionMembershipInstance) :=
    ⟨⟨.plus (.num 1) (.num 2), rfl⟩, by decide, by decide⟩
  simp [integerExpressionMembershipDec, bitDecode_bitEncode, hw, sum_feasible]

/-- The one-token list `(0, 1)` is only the expression `1`. -/
private theorem tokens_eq_num {e : IntExpr} (h : e.tokens = [(0, 1)]) : e = .num 1 := by
  cases e <;> simp_all [IntExpr.tokens]

/-- The expression `1` denotes `{1}`, which misses `2`. -/
private theorem one_infeasible :
    ¬ IntegerExpressionMembershipFeasible
      (([(0, 1)], 2) : IntegerExpressionMembershipInstance) := by
  rintro ⟨e, he, hmem⟩
  rw [tokens_eq_num he] at hmem
  simp [IntExpr.denote] at hmem

/-- The decision problem rejects the well-formed `2` in `1`. -/
example : WellFormed (([(0, 1)], 2) : IntegerExpressionMembershipInstance) ∧
    integerExpressionMembershipDec
      (bitEncode (([(0, 1)], 2) : IntegerExpressionMembershipInstance)) = false :=
  ⟨⟨⟨.num 1, rfl⟩, by decide, by decide⟩,
    by simp [integerExpressionMembershipDec, bitDecode_bitEncode, one_infeasible]⟩

/-- A token list that does not parse is no expression, so it is malformed. -/
example : ¬ WellFormed (([(2, 0), (0, 1)], 1) : IntegerExpressionMembershipInstance) := by
  rintro ⟨⟨e, he⟩, -⟩
  cases e with
  | num n => simp [IntExpr.tokens] at he
  | union f g => simp [IntExpr.tokens] at he
  | plus f g =>
    simp only [IntExpr.tokens, List.cons.injEq, true_and] at he
    cases f <;> cases g <;> simp_all [IntExpr.tokens]

/-- The number `0` makes `{0} ∪ {3}` contain `3`, so feasibility alone holds. -/
private theorem zero_feasible :
    IntegerExpressionMembershipFeasible (([(1, 0), (0, 0), (0, 3)], 3) :
      IntegerExpressionMembershipInstance) :=
  ⟨.union (.num 0) (.num 3), rfl, Or.inr rfl⟩

/-- Well-formedness requires positive numbers, so the decision problem rejects the `0`. -/
example : ¬ WellFormed (([(1, 0), (0, 0), (0, 3)], 3) : IntegerExpressionMembershipInstance) ∧
    integerExpressionMembershipDec (bitEncode (([(1, 0), (0, 0), (0, 3)], 3) :
      IntegerExpressionMembershipInstance)) = false := by
  have hw : ¬ WellFormed (([(1, 0), (0, 0), (0, 3)], 3) : IntegerExpressionMembershipInstance) :=
    fun h => absurd h.2.1 (by decide)
  exact ⟨hw, by simp [integerExpressionMembershipDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the target `0`. -/
example : ¬ WellFormed (([(0, 1)], 0) : IntegerExpressionMembershipInstance) :=
  fun h => absurd h.2.2 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : integerExpressionMembershipDec [true] = false := by
  have h : bitDecode (α := IntegerExpressionMembershipInstance) [true] = none := rfl
  simp [integerExpressionMembershipDec, h]

end MetaMathlibExt.Complexity.NPComplete.IntegerExpressionMembership
