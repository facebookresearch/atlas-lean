/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThreeNameAnonymousPrimaryVeto
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Enumerate the three nominations with four names in both arms.
-- One opposite pair exchanges the two primary sources while the
-- other pair stays put. This is not a global exchange.
example :
    let p : Fin 4 → ℕ := ![3,1,3,1]; let q : Fin 4 → ℕ := ![1,3,1,3]
    let P : Fin 4 → ℕ := ![1,3,3,1]; let Q : Fin 4 → ℕ := ![3,1,1,3]
    let single := fun (p q : Fin 4 → ℕ) (i : Fin 4) => (i.val+1)*∑ j,if j=i then 0 else p j+q j
    let both := fun (p q : Fin 4 → ℕ) (i : Fin 4) => (i.val+1)*
      ∑ j,∑ k,if j=i ∨ k=i then 0 else p j*q k
    (∀ i,single p q i=single P Q i ∧ both p q i=both P Q i) ∧ p 0≠P 0 ∧ p 2≠Q 2 := by
  intro p q P Q single both; refine ⟨?_,by decide⟩; intro i; fin_cases i <;> decide
