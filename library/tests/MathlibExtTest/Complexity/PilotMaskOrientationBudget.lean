/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PilotMaskOrientationBudget
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Actual positive ticket laws on all five-bit error masks. With an
-- even pilot, reversing the full coefficient is exactly complementation
-- of every error bit. For the one-site pilot, its missing-one partner
-- and the full probe give opposite three-replica moment numerators.
example :
    let χ := fun (m x : ℕ) => ∏ i : Fin 5,if m.testBit i.val && x.testBit i.val then (-1:ℤ) else 1
    let tickets := fun pilot (s : ℤ) x => 10+(∑ i : Fin 5,χ (31-2^i.val) x)+χ pilot x+s*χ 31 x
    let resp := fun pilot s mask => ∑ x : Fin 32,tickets pilot s x.val*χ mask x.val
    (∀ x : Fin 32,0<tickets 3 1 x.val ∧ tickets 3 1 x.val=tickets 3 (-1) (31-x.val)) ∧
      resp 1 1 31*resp 1 1 30*resp 1 1 1=32^3 ∧
      resp 1 (-1) 31*resp 1 (-1) 30*resp 1 (-1) 1= -(32^3) := by
  intro χ tickets resp; refine ⟨?_,?_,?_⟩
  · intro x; fin_cases x <;> decide
  · decide
  · decide
