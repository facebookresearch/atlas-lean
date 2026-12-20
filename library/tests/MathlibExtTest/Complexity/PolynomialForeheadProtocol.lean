/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PolynomialForeheadProtocol

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

example {V : Type*} (own : V → Fin 4) (terms : Finset (Finset V))
    (h : ∀ S ∈ terms, S.card ≤ 3) :
    ∃ msg : (j : Fin 4) → ({i : V // own i ≠ j} → ZMod 2) → ZMod 2,
      ∀ x : V → ZMod 2, (∑ j, msg j (fun i => x i.val)) = ∑ S ∈ terms, ∏ i ∈ S, x i :=
  polynomial_forehead_protocol own terms fun S hS => Nat.lt_succ_of_le (h S hS)
