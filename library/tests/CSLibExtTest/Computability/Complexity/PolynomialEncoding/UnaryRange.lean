/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryRange
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Tests for unary-range concatenation and unary-length binary encoding

Tests covered in this file:
- Public statement check for `polyLength` and concrete length encodings for 0 and 5.
- Public statement check for `polyRange` building a framed list of binary naturals `0, ..., n - 1`,
  checked on empty and 3-element inputs.
-/

namespace CSLibExtTest.Computability.Complexity.PolynomialEncoding.UnaryRange

open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt BitstringEncoding ComplexityTheory _root_.Computability
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode)

/-- `polyLength` gives polynomial-time binary encoding of unary length; check lengths 0 and 5. -/
example : IsPolyTime (fun x : List Bool => encodeNat x.length) ∧
    encodeNat ([] : List Bool).length = [] ∧
    encodeNat (List.replicate 5 false).length = [true, false, true] :=
  ⟨polyLength, rfl, rfl⟩

/-- `polyRange` constructs the framed range `0, ..., x.length - 1` in polynomial time; check
empty and length-3 inputs. -/
example :
    IsPolyTime (fun x : List Bool =>
      (List.range x.length).flatMap fun i => delimit (encodeNat i)) ∧
    ((List.range ([] : List Bool).length).flatMap fun i => delimit (encodeNat i)) = [] ∧
    ((List.range [false, false, false].length).flatMap fun i => delimit (encodeNat i)) =
      bitEncode ([0, 1, 2] : List ℕ) :=
  ⟨polyRange (f := fun _ i => delimit (encodeNat i))
      (polyAfterFrame.comp (polyLength.comp polyDelimit)) (polyConst []) (polyDecode polyEncode),
    rfl, rfl⟩

end CSLibExtTest.Computability.Complexity.PolynomialEncoding.UnaryRange
