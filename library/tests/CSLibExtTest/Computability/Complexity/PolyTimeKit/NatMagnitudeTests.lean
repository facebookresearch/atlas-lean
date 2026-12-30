/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolyTimeKit.NatMagnitude

/-!
# Regression clients for magnitudes of natural numbers and the successor

Uses of the lemmas of `CSLibExt.Computability.Complexity.PolyTimeKit.NatMagnitude`.
-/

public section

open MetaMathlibExt ComplexityTheory BitstringEncoding Cslib.Complexity

namespace Cslib.Complexity.PolyTimeKit.Tests

example : IsPolyTime fun x : ℕ × ℕ => (x.1 + 1) * (x.2 + 1) :=
  polyMulNat (polySuccNat (polyFst isPolyTime_id)) (polySuccNat (polySnd isPolyTime_id))

/-- Every entry of an encoded list of naturals is below two to the power of the length of the
encoding of the whole list. -/
theorem entries_lt (l : List ℕ) : ∀ n ∈ l, n < 2 ^ (bitEncode l).length :=
  fun _ h => lt_two_pow_length_of_mem h

example : 5 < 2 ^ (bitEncode (5 : ℕ)).length := lt_two_pow_length_bitEncode 5

end Cslib.Complexity.PolyTimeKit.Tests

end
