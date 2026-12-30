/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.ETR
meta import CSLibExt.Complexity.ETR

/-! # Written forms, lengths and codes of first-order formulas over the reals -/

open Cslib.Complexity.ETR

/-- The formula $(\exists X_1)\,((1 + 1) \cdot X_1) = (1 + 1)$. -/
private def double : Formula :=
  .ex 0 (.eq (.mul (.add .one .one) (.var 0)) (.add .one .one))

-- `( ∃ X₁ )` has four symbols, `((1 + 1) · X₁)` nine, `=` one and `(1 + 1)` five.
#guard double.length = 19
#guard double.freeVars = ∅
#guard (Formula.neg (.lt .zero (.var 3))).length = 6
#guard (Formula.neg (.lt .zero (.var 3))).freeVars = {3}
#guard (Formula.all 2 (.le (.var 2) (.var 5))).freeVars = {5}

-- The existential prefix quantifies `var 0`, …, `var (n - 1)`, outermost first.
#guard existsPrefix 2 (.eq (.var 0) (.var 1)) = .ex 0 (.ex 1 (.eq (.var 0) (.var 1)))
#guard (existsPrefix 2 (.eq (.var 0) (.var 1))).freeVars = ∅

-- Codes of symbols, and their inverse.
#guard Symbol.code (.var 4) = 19
#guard Symbol.ofCode 19 = .var 4
#guard (List.range 40).all fun k => (Symbol.ofCode k).code == k

-- Binary-expansion terms have at most `12 ⌊log₂ k⌋ + 1` symbols.
#guard (Term.binary 13).symbols.length ≤ 12 * 3 + 1
#guard (List.range 200).all fun k => decide ((Term.binary k).symbols.length ≤ 12 * Nat.log 2 k + 1)

/-- The formula above is an existential sentence. -/
private theorem double_isExistentialSentence : double.IsExistentialSentence :=
  ⟨by unfold Formula.IsSentence; decide, 1,
    .eq (.mul (.add .one .one) (.var 0)) (.add .one .one), trivial, rfl⟩

/-- The formula above is true. -/
private theorem double_isTrue : double.IsTrue := by
  refine ⟨1, ?_⟩ -- the witness `X₁ = 1`
  simp only [Formula.Holds, Term.eval, Function.update_self, mul_one]

/-- ETR accepts the bitstring encoding of the written form of the formula above. -/
example : etr (MetaMathlibExt.BitstringEncoding.bitEncode double.symbols) = true :=
  (etr_eq_true_iff _).mpr ⟨double, double_isExistentialSentence, double_isTrue, rfl⟩

/-- A formula with a free variable is not a sentence. -/
example : ¬(Formula.eq (.var 0) .zero).IsSentence := by
  unfold Formula.IsSentence
  decide
