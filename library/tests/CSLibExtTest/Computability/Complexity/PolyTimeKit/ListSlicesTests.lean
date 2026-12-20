/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolyTimeKit.ListSlices
public import CSLibExt.Computability.Complexity.PolyTimeKit.NatBasic

/-!
# Regression clients for prepending, prefixes, suffixes, reversal and existential tests

Small list algorithms proved polynomial-time with the lemmas of
`CSLibExt.Computability.Complexity.PolyTimeKit.ListSlices`.
-/

public section

open MetaMathlibExt ComplexityTheory BitstringEncoding Cslib.Complexity

namespace Cslib.Complexity.PolyTimeKit.Tests

/-- Rotating a list by a number of positions: the suffix after them, then the prefix before them. -/
def rotate (x : List ℕ × ℕ) : List ℕ := x.1.drop x.2 ++ x.1.take x.2

theorem isPolyTime_rotate : IsPolyTime rotate :=
  polyListAppend (polyListDrop (polySnd isPolyTime_id) (polyFst isPolyTime_id))
    (polyListTake (polySnd isPolyTime_id) (polyFst isPolyTime_id))

example : IsPolyTime fun x : List ℕ × ℕ => (x.2 :: x.1).reverse :=
  polyListReverse (polyCons (polySnd isPolyTime_id) (polyFst isPolyTime_id))

example : IsPolyTime fun x : List ℕ × ℕ => x.1.any fun b => decide (b = x.2) || decide (b < 1) :=
  polyListAny (c := fun x : List ℕ × ℕ => x.2) (l := fun x => x.1)
    (g := fun t : ℕ × ℕ => decide (t.2 = t.1) || decide (t.2 < 1)) (polySnd isPolyTime_id)
    (polyFst isPolyTime_id)
    (polyOr (polyEqNat (polySnd isPolyTime_id) (polyFst isPolyTime_id))
      (polyLtNat (polySnd isPolyTime_id) (isPolyTime_const 1)))

end Cslib.Complexity.PolyTimeKit.Tests

end
