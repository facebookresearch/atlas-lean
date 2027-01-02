/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.IncrementTwoBinReference
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Enumerate the two-reading increments and the two-bin starts for two
-- different nine-ticket laws. Counts include the 3:1 reference drift.
example :
    let p : Fin 3 → ℕ := ![1,4,4]; let q : Fin 3 → ℕ := ![2,5,2]
    let shift := fun (j k : ℕ) => (if j=k then 3 else 0)+(if j+1=k then 1 else 0)
    let raw := fun (p : Fin 3 → ℕ) k => ∑ i,∑ j,p i*p j*shift (i.val+2-j.val) k
    let top := fun (p : Fin 3 → ℕ) (a : ℕ) k => ∑ i,p i*((3-a)*shift i.val k+a*shift (i.val+1) k)
    (∀ k : Fin 6,raw p k.val=raw q k.val ∧ top p 1 k.val=top q 2 k.val) ∧ p 0≠q 0 := by
  intro p q shift raw top; refine ⟨?_,by decide⟩; intro k; fin_cases k <;> decide
