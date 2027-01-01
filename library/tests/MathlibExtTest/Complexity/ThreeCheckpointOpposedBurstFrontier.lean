/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThreeCheckpointOpposedBurstFrontier
import Mathlib.Tactic

open Finset

-- Compare layouts with the same observed short-burst protection but
-- different long-burst penalties. Enumerate all fifteen actual rotations.
example :
    let fails := fun (w : Fin 3 → ℕ) (k : ℕ) => ∑ s : Fin 15,
      if (∑ i : Fin 3,if (w i+s.val)%15<k then 1 else (0:ℕ))≥2 then 1 else (0:ℕ)
    let a : Fin 3 → ℕ := ![0,3,6]; let b : Fin 3 → ℕ := ![0,3,7]
    fails a 3=fails b 3 ∧ fails a 10=11 ∧ fails b 10=12 := by decide
