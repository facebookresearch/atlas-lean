/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.NonDivisibilityOfProductPolynomialMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListChecks

/-! # Tests of the non-divisibility of a product polynomial verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.NonDivisibilityOfProductPolynomial

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.ListChecks (chainTo_def isRange_def)

example : nonDivisibilityOfProductPolynomialDec ∈ Cslib.Complexity.NP :=
  nonDivisibilityOfProductPolynomial_mem_NP

-- The factor `z - 1`: terms `1 · z¹` and `(-1) · z⁰`.
private abbrev zSubOne : List ((ℕ × ℕ) × ℕ) := [((1, 0), 1), ((0, 1), 0)]

-- The step of the first kind with modulus `1`, which keeps every term.
private abbrev idHdr : Hdr := (false, (1, (0, (0, (0, (0, (0, 0)))))))

-- `z ^ 2 - 1` does not divide `z - 1`: at the root `-1` of order `d = 2`, a step of the second
-- kind with `X = 2` and `y = 1` keeps the class `1` and negates the class `0`, which gives
-- `z + 1` at modulus `1`, of value `2`.
private abbrev goodCert : Cert :=
  ((2, (3, [0, 1, 2])), (1, [(2, ([(2, (idHdr, ([], [(((1, 0), 1), (0, 0)),
      (((0, 1), 0), (0, 0))]))),
    (1, ((true, (2, (1, (0, (1, (1, (0, 1))))))), ([(0, 0), (0, 0), (1, 0)],
      [(((1, 0), 1), (0, 1)), (((1, 0), 0), (0, 0))])))],
    ((1, (idHdr, ([(0, 0), (0, 0), (0, 1)], [(((1, 0), 1), (1, 0)), (((1, 0), 0), (0, 0))]))),
      ([((1, 0), (0, 0)), ((1, 0), (1, 0))], ((0, 0), (2, 0))))))]))

example : verify (bitEncode (([zSubOne], 2) : NonDivisibilityOfProductPolynomialInstance),
    bitEncode goodCert) = true := by
  rw [verify_decode (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp only [check, zipAll, chainOk, stepOk, sumsOk, isRange_def, chainTo_def]
  decide

-- At modulus `d = 1` the value of `z - 1` is `0`: running sums with equal totals are rejected.
example : verify (bitEncode (([zSubOne], 1) : NonDivisibilityOfProductPolynomialInstance),
    bitEncode (((1, (3, [0, 1, 2])), (1, [(2, ([(1, (idHdr, ([], [(((1, 0), 1), (0, 0)),
      (((0, 1), 0), (0, 0))])))], ((1, (idHdr, ([(0, 0), (0, 0), (0, 1)],
        [(((1, 0), 1), (1, 0)), (((0, 1), 0), (0, 0))]))),
      ([((1, 0), (0, 0)), ((0, 1), (1, 0))], ((0, 0), (1, 1))))))])) : Cert)) = false := by
  rw [verify_decode (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp only [check, zipAll, chainOk, stepOk, sumsOk, isRange_def, chainTo_def]
  decide

-- A step of the second kind needs `X y = 1 + s qy`: here `y = 0`.
example : verify (bitEncode (([zSubOne], 2) : NonDivisibilityOfProductPolynomialInstance),
    bitEncode (((2, (3, [0, 1, 2])), (1, [(2, ([(2, (idHdr, ([],
      [(((1, 0), 1), (0, 0)), (((0, 1), 0), (0, 0))]))),
      (1, ((true, (2, (1, (0, (0, (0, (0, 1))))))), ([(0, 0), (0, 0), (1, 0)],
        [(((1, 0), 0), (0, 1)), (((1, 0), 0), (0, 0))])))],
      ((1, (idHdr, ([(0, 0), (0, 0), (0, 1)], [(((1, 0), 0), (0, 0)), (((1, 0), 0), (0, 0))]))),
        ([((1, 0), (0, 0)), ((1, 0), (1, 0))], ((0, 0), (2, 0))))))])) : Cert)) = false := by
  rw [verify_decode (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp only [check, zipAll, chainOk, stepOk, sumsOk, isRange_def, chainTo_def]
  decide

-- `N = 0` makes the instance malformed.
example : verify (bitEncode (([zSubOne], 0) : NonDivisibilityOfProductPolynomialInstance),
    bitEncode goodCert) = false := by
  rw [verify_decode (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp only [check, zipAll, chainOk, stepOk, sumsOk, isRange_def, chainTo_def]
  decide

end MetaMathlibExt.Complexity.NPComplete.NonDivisibilityOfProductPolynomial
