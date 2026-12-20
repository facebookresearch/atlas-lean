/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolyTimeKit.NatArith

/-!
# Regression clients for subtraction, division, square roots and powers of two

Arithmetic expressions proved polynomial-time with the lemmas of
`CSLibExt.Computability.Complexity.PolyTimeKit.NatArith`.
-/

public section

open MetaMathlibExt ComplexityTheory BitstringEncoding Cslib.Complexity

namespace Cslib.Complexity.PolyTimeKit.Tests

/-- A mixed natural-number expression. -/
def mixNat (x : ℕ × ℕ) : ℕ := (x.1 - x.2) / (x.2 + 1) + max (Nat.sqrt x.1) x.1.size

theorem isPolyTime_mixNat : IsPolyTime mixNat :=
  polyAddNat (polyDivNat (polySubNat (polyFst isPolyTime_id) (polySnd isPolyTime_id))
      (polyAddNat (polySnd isPolyTime_id) (isPolyTime_const 1)))
    (polyMaxNat (polySqrtNat (polyFst isPolyTime_id)) (polySizeNat (polyFst isPolyTime_id)))

/-- Two to the length of a list of Booleans. -/
def twoPowLength (l : List Bool) : ℕ := 2 ^ l.length

theorem isPolyTime_twoPowLength : IsPolyTime twoPowLength :=
  polyPow2Nat (polyListLength isPolyTime_id) Polynomial.X
    (fun l => by simpa using length_le_length_bitEncode l)

example : IsPolyTime fun x : ℕ × ℕ => if x.1 ≤ x.2 then x.2 - x.1 else x.1 - 1 :=
  polyIfProp (polyLeNat (polyFst isPolyTime_id) (polySnd isPolyTime_id))
    (polySubNat (polySnd isPolyTime_id) (polyFst isPolyTime_id))
    (polyPredNat (polyFst isPolyTime_id))

end Cslib.Complexity.PolyTimeKit.Tests

end
