/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.FormalFormulaMeasure
import Mathlib.Data.Fintype.BigOperators

/-! # Tests for the leaf bound and the quarter threshold -/

open Cslib.Complexity

namespace CSLibExtTest.FormalFormulaMeasure

private abbrev OneBitTable := (Fin 1 → Bool) → Bool

-- Charge just the rising edge on a one-bit input. Its complement gets no charge.
private def rising (a b : Bool) : ℕ := if a = false ∧ b = true then 1 else 0

private def rise (f : OneBitTable) : ℕ := rising (f (fun _ => false)) (f (fun _ => true))

private theorem formal : IsFormalFormulaMeasure rise := by
  have hAnd (a b c d : Bool) : rising (a && c) (b && d) ≤ rising a b + rising c d := by
    decide +revert
  have hOr (a b c d : Bool) : rising (a || c) (b || d) ≤ rising a b + rising c d := by
    decide +revert
  exact ⟨by decide, fun f g => hAnd _ _ _ _, fun f g => hOr _ _ _ _⟩

example : rise (fun x => x 0) = 1 ∧ rise (fun x => !(x 0)) = 0 := by decide

-- c=1 must exclude the zero-measure tables. Rounding c/4 down would wrongly count all four.
example : Fintype.card OneBitTable = 4 ∧
    Fintype.card {g : OneBitTable // 1 ≤ 4 * rise g} = 1 := by
  constructor
  · simp [OneBitTable]
  · apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨fun x => x 0, by decide⟩, ?_⟩
    rintro ⟨g, hg⟩
    have h : g (fun _ => false) = false ∧ g (fun _ => true) = true := by
      by_contra hn
      simp [rise, rising, hn] at hg
    apply Subtype.ext
    funext x
    have hx : x = fun _ => x 0 := funext fun i => congrArg x (Fin.eq_zero i)
    change g x = x 0
    calc g x = g (fun _ => x 0) := congrArg g hx
         _ = x 0 := by cases x 0 <;> first | exact h.1 | exact h.2

example : Fintype.card OneBitTable ≤ 4 * Fintype.card {g : OneBitTable // 1 ≤ 4 * rise g} :=
  formal.quarter_bound (f := fun x => x 0) (by decide)

private def tree : BooleanFormula 1 := .not (.or (.not (.input 0)) (.input 0))

example : tree.leafCount = 2 ∧ tree.binaryGateCount = 1 ∧ tree.size = 3 := by decide

example : rise (fun x => tree.eval x) ≤ 2 ∧ rise (fun x => !(tree.eval x)) ≤ 2 :=
  formal.le_leafCount (F := tree) ⟨trivial, trivial⟩

-- At width zero the two constant tables still count even though there are no literals.
example (μ : ((Fin 0 → Bool) → Bool) → ℕ) (h : IsFormalFormulaMeasure μ) :
    2 ≤ 4 * Fintype.card {g : (Fin 0 → Bool) → Bool // 0 ≤ 4 * μ g} := by
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_zero, pow_one] using
    h.quarter_bound (f := fun _ => true) (Nat.zero_le _)

end CSLibExtTest.FormalFormulaMeasure
