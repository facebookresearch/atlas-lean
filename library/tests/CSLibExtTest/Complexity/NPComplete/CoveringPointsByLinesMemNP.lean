/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CoveringPointsByLinesMemNP

/-! # Tests of the covering-points verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.CoveringPointsByLines

open MetaMathlibExt.BitstringEncoding

example : coveringPointsByLinesDec ∈ Cslib.Complexity.NP := coveringPointsByLines_mem_NP

private abbrev a : Pt := ((0, 1), (0, 0))
private abbrev b : Pt := ((0, 1), (2, 0))
private abbrev d : Pt := ((0, 0), (1, 0))

-- Vertical line with negative abscissa, and a singleton off that line.
example : verify (bitEncode (([a, b, ((0, 1), (1, 0)), d], 2) : CoveringPointsByLinesInstance),
    bitEncode ([(a, b), (d, d)] : Cert)) = true := by decide +kernel

-- A vanishing determinant for equal endpoints does not certify the whole plane.
example : verify (bitEncode (([a, b], 1) : CoveringPointsByLinesInstance),
    bitEncode ([(a, a)] : Cert)) = false := by decide +kernel

-- Repeated points compare equal despite different signed representations.
example : verify (bitEncode (([a, ((1, 2), (1, 1))], 1) : CoveringPointsByLinesInstance),
    bitEncode ([(a, b)] : Cert)) = false := by decide +kernel

-- A cover exceeding the budget is not a certificate.
example : verify (bitEncode (([a, b], 1) : CoveringPointsByLinesInstance),
    bitEncode ([(a, a), (b, b)] : Cert)) = false := by decide +kernel

-- Noncanonical budget two, empty point set and empty certificate.
example : verify (delimit [] ++ [false], []) = true := by decide

example : verify (delimit [], []) = false := by decide
example : verify ([true], []) = false := by decide
example : verify (delimit [] ++ [true], [true]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.CoveringPointsByLines
