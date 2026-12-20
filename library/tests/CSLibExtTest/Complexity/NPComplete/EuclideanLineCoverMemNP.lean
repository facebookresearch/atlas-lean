/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.EuclideanLineCoverMemNP

/-!
# Tests of the EUCLIDEAN LINE COVER verifier

Checks `euclideanLineCover_mem_NP`, a yes-instance combining a non-integer rational intersection of
three lines with a single horizontal line, a single vertical line, rejection of a degenerate zero
line in an instance, the certificate behavior with a zero line (a zero pair `(lzero, lzero)` covers
no line, while `(lv, lzero)` still specifies a valid point on `lv` and covers `lv`), rejection of a
parallel pair certified by one entry, rejection of proportional and differently signed duplicate
lines, rejection of a certificate exceeding the budget, and empty-instance (with noncanonical
positive budget), zero-budget, and malformed-encoding boundary cases.
-/

namespace CSLibExtTest.Complexity.NPComplete.EuclideanLineCoverMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.EuclideanLineCover

example : euclideanLineCoverDec ∈ Cslib.Complexity.NP := euclideanLineCover_mem_NP

-- Lines:
-- `l1`: 2x + y = 1
-- `l2`: x - y = 0
-- `l3`: 3x = 1   (concurrent with `l1` and `l2` at `(1/3, 1/3)`)
-- `lh`: 2y = 3   (horizontal, `a = 0, b ≠ 0`)
-- `lv`: 2x = 3   (vertical, `a ≠ 0, b = 0`)
-- `lp`: 2x = 1   (parallel to `lv`)
private abbrev l1 : Line := ((2, 0), (1, 0), (1, 0))
private abbrev l2 : Line := ((1, 0), (0, 1), (0, 0))
private abbrev l3 : Line := ((3, 0), (0, 0), (1, 0))
private abbrev lh : Line := ((0, 0), (2, 0), (3, 0))
private abbrev lv : Line := ((2, 0), (0, 0), (3, 0))
private abbrev lp : Line := ((2, 0), (0, 0), (1, 0))
private abbrev lzero : Line := ((0, 0), (0, 0), (0, 0))

-- Three lines concurrent at `(1/3, 1/3)` plus a horizontal line, covered by two points.
example : verify (bitEncode (([l1, l2, l3, lh], 2) : EuclideanLineCoverInstance),
    bitEncode ([(l1, l2), (lh, lh)] : Cert)) = true := by decide +kernel

-- A single vertical line covered by the `a₁ ≠ 0` single-line branch.
example : verify (bitEncode (([lv], 1) : EuclideanLineCoverInstance),
    bitEncode ([(lv, lv)] : Cert)) = true := by decide +kernel

-- A degenerate line `(0, 0, 0)` makes the instance ill-formed.
example : verify (bitEncode (([lzero], 1) : EuclideanLineCoverInstance),
    bitEncode ([(lzero, lzero)] : Cert)) = false := by decide +kernel

-- A zero pair `(lzero, lzero)` in the certificate covers no line.
example : verify (bitEncode (([lv], 1) : EuclideanLineCoverInstance),
    bitEncode ([(lzero, lzero)] : Cert)) = false := by decide +kernel

-- A mixed pair `(lv, lzero)` has zero determinant and `a₁ ≠ 0`, so it yields `(3/2, 0)` on `lv`.
example : verify (bitEncode (([lv], 1) : EuclideanLineCoverInstance),
    bitEncode ([(lv, lzero)] : Cert)) = true := by decide +kernel

-- Two parallel lines cannot be covered by one certificate pair.
example : verify (bitEncode (([lv, lp], 1) : EuclideanLineCoverInstance),
    bitEncode ([(lv, lp)] : Cert)) = false := by decide +kernel

-- Proportional lines (`2x + y = 1` and `-4x - 2y = -2`) compare equal as point sets and fail
-- distinctness.
example : verify (bitEncode (([l1, ((0, 4), (0, 2), (0, 2))], 1) : EuclideanLineCoverInstance),
    bitEncode ([(l1, l1)] : Cert)) = false := by decide +kernel

-- The same line written with shifted `(p, q)` signed representations fails distinctness.
example : verify (bitEncode (([l1, ((3, 1), (2, 1), (2, 1))], 1) : EuclideanLineCoverInstance),
    bitEncode ([(l1, l1)] : Cert)) = false := by decide +kernel

-- A certificate with more entries than the budget `K` is rejected.
example : verify (bitEncode (([lv, lp], 1) : EuclideanLineCoverInstance),
    bitEncode ([(lv, lv), (lp, lp)] : Cert)) = false := by decide +kernel

-- Empty line list with noncanonical budget four (`[false, false]`) and empty certificate.
example : verify (delimit [] ++ [false, false], []) = true := by decide

-- Zero budget (with empty or nonempty line list) and malformed encodings are rejected.
example : verify (bitEncode (([lv], 0) : EuclideanLineCoverInstance), []) = false ∧
    verify (delimit [], []) = false ∧
    verify ([true, false], []) = false ∧
    verify (bitEncode (([lv], 1) : EuclideanLineCoverInstance), [true]) = false := by
  decide +kernel

end CSLibExtTest.Complexity.NPComplete.EuclideanLineCoverMemNP
