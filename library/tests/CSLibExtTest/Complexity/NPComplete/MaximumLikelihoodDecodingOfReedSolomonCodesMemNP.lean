/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MaximumLikelihoodDecodingOfReedSolomonCodesMemNP

/-!
# MAXIMUM-LIKELIHOOD DECODING OF REED-SOLOMON CODES membership tests

Check field arithmetic modulo `f`, the Frobenius-inverse irreducibility checker (including degree 1,
degree 3, and a reducible degree-4 polynomial with no linear factor), Horner evaluation, and the
raw verifier on yes-instances (including noncanonical binary naturals), no-instances, and malformed
or truncated encodings.
-/

namespace CSLibExtTest.Complexity.NPComplete.MaximumLikelihoodDecodingOfReedSolomonCodesMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MaximumLikelihoodDecodingOfReedSolomonCodes

example : maximumLikelihoodDecodingOfReedSolomonCodesDec ∈ Cslib.Complexity.NP :=
  maximumLikelihoodDecodingOfReedSolomonCodes_mem_NP

/-! ### Field arithmetic and irreducibility certificates -/

-- Over `F_4 = F_2[X] / (1 + X + X²)`: `α * α = 1 + α` and `α * (1 + α) = 1`.
example : polyMulMod [true, true] [false, true] [false, true] = [true, true] := by decide
example : polyMulMod [true, true] [false, true] [true, true] = [true, false] := by decide

-- Over `F_8 = F_2[X] / (1 + X + X³)`: `α² * α = 1 + α`.
example : polyMulMod [true, true, false] [false, false, true] [false, true, false] =
    [true, true, false] := by decide

-- Degree 1 (`f = 1 + X`): empty irreducibility certificate passes.
example : irredCheck [true] [] = true := by decide

-- Degree 2 irreducible (`1 + X + X²`) vs reducible (`1 + X² = (1 + X)²`).
example : irredCheck [true, true] [[true, false]] = true := by decide
example : ∀ a b : Bool, irredCheck [true, false] [[a, b]] = false := by decide

-- Degree 3 irreducible (`1 + X + X³`): inverses of `X² + X` and `X⁴ + X ≡ X²` are `1 + X` and
-- `1 + X + X²`.
private abbrev f8Tail : List Bool := [true, true, false]
private abbrev f8Bits : List Bool := [true, true, false, true]
private abbrev f8Us : List (List Bool) := [[true, true, false], [true, true, true]]

example : irredCheck f8Tail f8Us = true := by decide

-- Degree 4 reducible without linear factors: `f = (1 + X + X²)² = 1 + X² + X⁴`.
-- `X² + X` is coprime to `f`, but `X⁴ + X ≡ 1 + X + X² (mod f)` is a zero divisor, so no second
-- certificate vector can pass.
example : ∀ u1 u2 u3 : Bool × Bool × Bool × Bool,
    irredCheck [true, false, true, false]
      [[u1.1, u1.2.1, u1.2.2.1, u1.2.2.2],
       [u2.1, u2.2.1, u2.2.2.1, u2.2.2.2],
       [u3.1, u3.2.1, u3.2.2.1, u3.2.2.2]] = false := by
  intro u1 u2 u3
  have hno : ∀ a b c d : Bool,
      polyMulMod [true, false, true, false] [a, b, c, d]
        (List.zipWith xor
          (polyMulMod [true, false, true, false]
            (polyMulMod [true, false, true, false]
              (mulXMod [true, false, true, false] (oneOf [true, false, true, false]))
              (mulXMod [true, false, true, false] (oneOf [true, false, true, false])))
            (polyMulMod [true, false, true, false]
              (mulXMod [true, false, true, false] (oneOf [true, false, true, false]))
              (mulXMod [true, false, true, false] (oneOf [true, false, true, false]))))
          (mulXMod [true, false, true, false] (oneOf [true, false, true, false]))) ≠
        oneOf [true, false, true, false] := by
    decide
  simp only [irredCheck, irredLoop, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  right; left
  exact hno u2.1 u2.2.1 u2.2.2.1 u2.2.2.2

/-! ### End-to-end verifier tests over `F_8` -/

-- Four points `0, 1, α, α²` in `F_8`, degree bound `k = 2`. Message `p(T) = α T + 1` (Horner order
-- `[α, 1]`) evaluates to `(1, 1 + α, 1 + α², α)`. Target flips the last coordinate to `0`.
private abbrev ptsF8 : List (List Bool) :=
  [[false, false, false], [true, false, false], [false, true, false], [false, false, true]]

private abbrev tgtF8 : List (List Bool) :=
  [[true, false, false], [true, true, false], [true, false, true], [false, false, false]]

private abbrev csF8 : List (List Bool) :=
  [[false, true, false], [true, false, false]]

private abbrev instF8 (k w : ℕ) : MaximumLikelihoodDecodingOfReedSolomonCodesInstance :=
  (f8Bits, ptsF8, k, tgtF8, w)

example : evalPoly f8Tail [false, false, true] csF8 = [false, true, false] := by decide
example : hammingCount f8Tail csF8 ptsF8 tgtF8 = 1 := by decide

-- Valid yes-instance and certificate pass the raw verifier.
example : verify (bitEncode (instF8 2 1), bitEncode (f8Us, csF8)) = true := by
  rw [verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- Noncanonical binary encodings of `k = 2` (`[false]`) and `w = 2` (`[false]`) are accepted.
example :
    verify
      (delimit (bitEncode f8Bits) ++
        (delimit (bitEncode ptsF8) ++
          (delimit [false] ++ (delimit (bitEncode tgtF8) ++ [false]))),
       bitEncode (f8Us, csF8)) = true := by
  have hx : bitDecode (α := MaximumLikelihoodDecodingOfReedSolomonCodesInstance)
      (delimit (bitEncode f8Bits) ++
        (delimit (bitEncode ptsF8) ++
          (delimit [false] ++ (delimit (bitEncode tgtF8) ++ [false])))) =
      some (instF8 2 2) := by
    decide +kernel
  rw [verify_iff hx (bitDecode_bitEncode _)]
  decide

-- Large binary distance bound `w = 2^80` is accepted without enumerating up to `w`.
example : verify (bitEncode (instF8 2 (2 ^ 80)), bitEncode (f8Us, csF8)) = true := by
  rw [verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- Wrong message polynomial (constant `0`, distance `3 > 1`) is rejected.
example : verify (bitEncode (instF8 2 1),
    bitEncode (f8Us, [[false, false, false], [false, false, false]])) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- Wrong certificate lengths (`us` too short or `cs` wrong degree) are rejected.
example : verify (bitEncode (instF8 2 1), bitEncode ([f8Us[0]], csF8)) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : verify (bitEncode (instF8 2 1), bitEncode (f8Us, [[true, false, false]])) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- Malformed instances: leading bit `0`, duplicate points, mismatched target length, `k > n`,
-- `w = 0`, and wrong point width are all rejected.
example : verify (bitEncode ([true, false, false], [[false, false]], 1, [[false, false]], 1),
    bitEncode ([[true, false]], [[false, false]])) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : verify (bitEncode (f8Bits, [ptsF8[0], ptsF8[0]], 1, [tgtF8[0], tgtF8[0]], 1),
    bitEncode (f8Us, [[true, false, false]])) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : verify (bitEncode (f8Bits, ptsF8, 2, tgtF8.take 3, 1),
    bitEncode (f8Us, csF8)) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : verify (bitEncode (instF8 5 1), bitEncode (f8Us, csF8)) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : verify (bitEncode (instF8 2 0), bitEncode (f8Us, csF8)) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : verify (bitEncode (f8Bits, [[false, false]], 1, [[false, false, false]], 1),
    bitEncode (f8Us, [[false, false, false]])) = false := by
  rw [Bool.eq_false_iff, ne_eq, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- Truncated instance or certificate encodings are rejected.
example (w : List Bool) : verify ([true], w) = false := by
  have h : bitDecode (α := MaximumLikelihoodDecodingOfReedSolomonCodesInstance) [true] = none :=
    rfl
  simp [verify, h]

example (x : List Bool) : verify (x, [true]) = false := by
  have h : bitDecode (α := Certificate) [true] = none := rfl
  simp [verify, h]

end CSLibExtTest.Complexity.NPComplete.MaximumLikelihoodDecodingOfReedSolomonCodesMemNP
