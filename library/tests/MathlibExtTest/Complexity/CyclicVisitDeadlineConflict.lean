/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CyclicVisitDeadlineConflict
import Mathlib.Tactic

open Finset

-- Count future service locations on the 21-tick clock directly. A service
-- at the start itself is not counted again before a full revolution.
private def meets (s : Fin 6 → ℕ) (k d : ℕ) := ∀ i : Fin 6,
  k ≤ ∑ j : Fin 6, if j≠i ∧ (s j+21-s i)%21≤d then 1 else 0
private instance instDecidableMeets (s : Fin 6 → ℕ) (k d : ℕ) : Decidable (meets s k d) := by
  unfold meets; infer_instance

example :
    let p : Fin 6 → ℕ := ![0,1,6,9,13,15]
    let q : Fin 6 → ℕ := ![0,1,5,10,12,15]
    meets p 2 8 ∧ ¬meets p 2 7 ∧ meets p 3 12 ∧ ¬meets p 3 11 ∧
      meets q 2 9 ∧ ¬meets q 2 8 ∧ meets q 3 11 ∧ ¬meets q 3 10 := by decide
