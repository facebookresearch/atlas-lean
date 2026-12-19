/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PlantedDisjointnessConditioning
import Mathlib.Tactic.NormNum

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

example :
    let l := fun j : Fin 3 => (decide (j=2),decide (j=1))
    (𝔼 t : Fin 3, 𝔼 s : Fin 3 → Fin 3, 𝔼 b : Bool × Bool,
      if decide (∃ i, Function.update (fun i => l (s i)) t b i = (true,true)) = false
        then (1:ℝ) else 0) = 3/4 := by
  simpa using (planted_disjointness_conditioning (n := 3) (fun _ _ => 1)).1
