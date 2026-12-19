/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.BinaryPrimeValues

namespace Cslib.Language

local instance instDecidablePrimeWord (w : List Bool) : Decidable (w ∈ binaryPrimeWords) :=
  inferInstanceAs (Decidable (Nat.ofBitsBE w).Prime)

local instance instDecidableCanonicalPrimeWord (w : List Bool) :
    Decidable (w ∈ canonicalBinaryPrimeWords) :=
  inferInstanceAs (Decidable (w ∈ binaryPrimeWords ∧ w.length = (Nat.ofBitsBE w).size))

-- Big-endian 10 denotes the even prime, not one.
example : [true, false] ∈ canonicalBinaryPrimeWords := by decide

example : [false, false, true, false] ∈ binaryPrimeWords ∧
    [false, false, true, false] ∉ canonicalBinaryPrimeWords := by decide

-- The prime length of 10010 does not make its value, eighteen, prime.
example : [true, false, false, true, false] ∉ binaryPrimeWords := by decide

example : [] ∉ binaryPrimeWords ∧ [true] ∉ binaryPrimeWords := by decide

-- Pump the first bit of 101, with empty prefix: four extra copies turn five into 125.
example : pump [] [true] [false, true] 1 ∈ canonicalBinaryPrimeWords ∧
    Nat.ofBitsBE (pump [] [true] [false, true] 5) = 125 ∧
    pump [] [true] [false, true] 5 ∉ binaryPrimeWords := by decide

-- Even a pumped block of value zero can force a larger multiple of five.
example : Nat.ofBitsBE (pump [true] [false] [true] 5) = 65 ∧
    pump [true] [false] [true] 5 ∉ binaryPrimeWords := by decide

end Cslib.Language
