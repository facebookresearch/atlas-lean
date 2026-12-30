/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.LongGapWitnessResonance
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Enumerate the oriented endpoint and interior-witness draws in a pair
-- of 60-ticket laws. The endpoints have unequal masses and both stay
-- put, while three internal bin counts change.
example :
    let x : Fin 5 → ℕ := ![5,12,12,21,10]; let y : Fin 5 → ℕ := ![5,18,18,9,10]
    let pair := fun (p : Fin 5 → ℕ) (d : ℕ) => ∑ i,∑ j,if i.val+d=j.val then p i*p j else 0
    let wit := fun (p : Fin 5 → ℕ) (d : ℕ) => ∑ i,∑ j,∑ k,
      if i.val+d=j.val ∧ i<k ∧ k<j then p i*p j*p k else 0
    (∀ d : Fin 5,pair x d.val=pair y d.val) ∧ wit x 3=wit y 3 ∧ wit x 4=wit y 4 ∧ x 2≠y 2 := by
  intro x y pair wit; refine ⟨?_,by decide,by decide,by decide⟩
  intro d; fin_cases d <;> decide
