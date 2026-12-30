/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolyTimeCircuits
import CSLibExt.Computability.Complexity.BoolClosure

/-!
# Tests for polynomial-size circuits of polynomial-time functions

These examples instantiate the circuit bound for a concrete polynomial-time predicate and check
the arithmetic helper of the layered circuits.
-/

namespace Cslib.Complexity.PolyTimeCircuits.Tests

open MetaMathlibExt.ComplexityTheory Cslib.Complexity.Classes Cslib.Complexity.NisanWigderson

-- The conjunction of the first random bit and the first input bit has polynomial-size circuits.
example : ∃ q : Polynomial ℕ, ∀ (x : List Bool) (m : ℕ), ∃ C : List (ACGate m),
    IsCircuit C ∧ C.length ≤ q.eval (x.length + m) ∧
      Computes C (fun r => (List.ofFn r).headD false && x.headD false) :=
  exists_circuit_of_isPolyTime (isPolyTime_heads (· && ·))

-- Quotient and remainder of 2 + 5 · 3 by 3.
example : (2 + 5 * 3) / 3 = 5 ∧ (2 + 5 * 3) % 3 = 2 := div_mod_add_mul 5 2 3 (by decide)

end Cslib.Complexity.PolyTimeCircuits.Tests
