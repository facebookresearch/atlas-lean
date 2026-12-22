/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OddParityQueryBound

open MathlibExt.Complexity.ParityTesting Finset
open scoped BigOperators

open Convexity

-- Even when only one of the n positions is missing, the tester cannot reject the zero word.
example (P : StdSimplex ℝ Bool) (query : Bool → Fin 2 → Fin 3)
    (accept : Bool → (Fin 2 → ZMod 2) → Bool) :
    let fail := fun (x : Fin 3 → ZMod 2) => P.weights.sum fun r w =>
      if accept r (x ∘ query r) then 0 else w
    (∀ x, (∑ i, x i) = 1 → fail x = 0) → fail 0 = 0 :=
  fun h => perfect_completeness_forces_acceptance (by decide) P query accept h 0
