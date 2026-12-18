/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.KeyTheorems.PrimesInP
import CSLibExt.Computability.Complexity.BoolClosure

/-!
# Tests for PRIMES is in P

`primesDec` decides primality of the decoded number, and both it and its complement, the
compositeness problem (with `0` and `1` counted as composite), are in `P`.
-/

public section

namespace CSLibExtTest.Complexity.KeyTheorems.PrimesInP

open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PrimesInP

example (n : ℕ) :
    primesDec (MetaMathlibExt.BitstringEncoding.bitEncode n) = decide (Nat.Prime n) := by
  simp only [primesDec, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode]

example : primesDec ∈ P := primes_in_P

example : primesDecᶜ ∈ P := compl_mem_P primes_in_P

end CSLibExtTest.Complexity.KeyTheorems.PrimesInP
