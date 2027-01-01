/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.DisperserIncidenceErasureBudget
import Mathlib.Tactic

/-! # Dispersal after seed-incidence deletions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.2, Definition 6.19 and Proposition 6.20, p. 182. Vadhan relates disperser support to ordinary neighborhood size. The adversarial incidence-deletion threshold and cheapest-row witnesses are proved here. -/

open MathlibExt.Combinatorics.DisperserIncidenceErasureBudget Finset
namespace DisperserIncidenceErasureBudgetTest
-- Each row hits the true output twice except row 2, which hits it once. On two inputs
-- the cheapest way to lose that output costs three incidences, despite only one lost vertex.
private def f (x : Fin 3) (d : Fin 3) : Bool := decide (d.val < (if x=2 then 1 else 2))
example : ∀ S : Finset (Fin 3), S.card=2 → 3 ≤ (bad f S {true}).card := by decide +kernel
example : (bad f {0,2} {true}).card = 3 ∧ (bad f {0,1} {true}).card = 4 := by decide +kernel
end DisperserIncidenceErasureBudgetTest
