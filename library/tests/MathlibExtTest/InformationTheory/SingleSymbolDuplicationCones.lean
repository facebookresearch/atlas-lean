/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SingleSymbolDuplicationCones
import Mathlib.Tactic

/-! # Confusion under repeated single-symbol duplication

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Vadhan treats ordinary symbol substitutions in words of equal length. Single-symbol duplications preserve run order rather than length; the reachability and budget formulas are derived here. -/

open MathlibExt.InformationTheory.SingleSymbolDuplicationCones Finset
namespace SingleSymbolDuplicationConesTest
-- The two-run parents have lengths (3,1) and (1,2). Their common minimal result has
-- lengths (3,2), costing the first parent one insertion and the second parent two.
private def x (i : Bool) : ℕ := if i then 0 else 2
private def y (i : Bool) : ℕ := if i then 1 else 0
example : applyScript x [true] = applyScript y [false,false] := by decide +kernel
example : ¬∃ L M : List Bool, L.length ≤ 1 ∧ M.length ≤ 1 ∧ applyScript x L=applyScript y M := by
  rw [overlap]; decide +kernel
end SingleSymbolDuplicationConesTest
