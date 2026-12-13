/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SixSiteNearCollisionTwin
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Explicit 40-ticket sources. Enumerate the window mass and the event
-- that two draws choose the same in-window ticket label (not ticket id).
-- The collision scales differ by a factor 8/9.
example :
    let p : Fin 6 → ℕ := ![12,12,4,4,4,4]; let q : Fin 6 → ℕ := ![13,13,2,5,5,2]
    let read := fun (p : Fin 6 → ℕ) (g : ℕ) (j : Fin 3) =>
      let w := fun (i : Fin 6) => i.val≥j.val ∧ i.val<j.val+3
      (∑ i,(if w i then p i else 0),∑ i,∑ l,if w i ∧ i=l then g*p i*p l else 0)
    (∀ j,read p 9 j=read q 8 j) ∧ p 0≠q 0 := by
  intro p q read; refine ⟨?_,by decide⟩; intro j; fin_cases j <;> decide
