/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolyTimeKit.Int
public import CSLibExt.Computability.Complexity.PolyTimeKit.List

/-!
# Regression clients for integer arithmetic

Integer algorithms proved polynomial-time with the lemmas of
`CSLibExt.Computability.Complexity.PolyTimeKit.Int`.
-/

public section

open MetaMathlibExt ComplexityTheory BitstringEncoding Cslib.Complexity

namespace Cslib.Complexity.PolyTimeKit.Tests

example : Decodable (List (List ℤ) × List ℤ) := inferInstance

/-- The dot product of two integer vectors, over the indices of the first. -/
def dotInt (x : List ℤ × List ℤ) : ℤ :=
  ((List.range x.1.length).map fun j => x.1.getD j 0 * x.2.getD j 0).sum

theorem isPolyTime_dotInt : IsPolyTime dotInt :=
  polyListSumInt (polyListRangeMap (n := fun x : List ℤ × List ℤ => x.1.length)
    (c := fun x => x) (g := fun t : (List ℤ × List ℤ) × ℕ => t.1.1.getD t.2 0 * t.1.2.getD t.2 0)
    (polyListLength (polyFst isPolyTime_id)) isPolyTime_id
    (polyMulInt (polyListGetD (polyFst (polyFst isPolyTime_id)) (polySnd isPolyTime_id)
        (isPolyTime_const 0))
      (polyListGetD (polySnd (polyFst isPolyTime_id)) (polySnd isPolyTime_id)
        (isPolyTime_const 0)))
    Polynomial.X (fun x => by
      have h1 := length_le_length_bitEncode x.1
      have h2 := length_bitEncode_prod x
      simp only [Polynomial.eval_X]
      omega))

/-- An integer expression with casts, quotients and comparisons. -/
def mixInt (x : ℤ × ℕ) : ℤ :=
  if x.1 < (x.2 : ℤ) then (x.1 - 1) / ((x.2 : ℤ) + 1) else -x.1 + ((x.1.toNat : ℕ) : ℤ)

theorem isPolyTime_mixInt : IsPolyTime mixInt :=
  polyIfProp (polyLtInt (polyFst isPolyTime_id) (polyCastInt (polySnd isPolyTime_id)))
    (polyEdivInt (polySubInt (polyFst isPolyTime_id) (isPolyTime_const 1))
      (polyAddInt (polyCastInt (polySnd isPolyTime_id)) (isPolyTime_const 1)))
    (polyAddInt (polyNegInt (polyFst isPolyTime_id))
      (polyCastInt (polyToNatInt (polyFst isPolyTime_id))))

example (z : ℤ) : (bitEncode z).length = z.natAbs.size + 3 := length_bitEncode_int z

example : (bitEncode ([] : List ℤ)).length = 0 := by simp only [bitEncode_nil, List.length_nil]

end Cslib.Complexity.PolyTimeKit.Tests

end
