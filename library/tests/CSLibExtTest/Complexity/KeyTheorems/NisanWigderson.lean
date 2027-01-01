/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.NisanWigderson

/-!
# Tests for the Impagliazzo–Wigderson theorem

These examples instantiate the hardness hypothesis with the constant $c = 1$.
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.NisanWigderson.Tests

open Cslib.Complexity.Classes

-- A function in E that needs 2^n gates at every length n derandomizes BPP.
example (f : List Bool → Bool) (hf : f ∈ E)
    (hard : ∀ n : ℕ, ∀ C : List (ACGate n), WellFormedCircuit C → IsModFree C →
      (∀ x : List Bool, x.length = n →
        (circuitEval C (fun i => x.getD (i : ℕ) false)).getLast? = some (f x)) →
          2 ^ n ≤ C.length) :
    BPP = MetaMathlibExt.ComplexityTheory.P :=
  nisan_wigderson ⟨f, hf, 1, one_pos, fun n C hwf hmf hc => by simpa using hard n C hwf hmf hc⟩

end MetaMathlibExt.Complexity.KeyTheorems.NisanWigderson.Tests
