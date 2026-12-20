/-
Copyright (c) 2026 Katsutoshi Hashimoto

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

MIT License. This file is adapted from Katsutoshi Hashimoto's cap-set-flag-lean4
at commit 9aca1739840709fe9da9b51a40950cd1f8bd6851:
CapSetFlag/Basic.lean, CapSetFlag/HyperplaneIdentities.lean,
CapSetFlag/CodimTwoFlag.lean, CapSetFlag/GridSymmetry.lean,
CapSetFlag/ExactSmallCaps.lean, and CapSetFlag/ExactDim5.lean.

ATLAS retains only the dependency closure for dimension five, adjusts it to the
pinned toolchain, and connects it to Mathlib's progression-free sets and the
existing dimension-three and dimension-four bounds.
-/

module

public import MathlibExt.Combinatorics.Additive.CapSetDimFive.Basic

/-!
# Largest cap set in dimension five: pencils 0 to 10

The dimension-five certificate, checked in Lean's kernel on the pencils (6, 20, 20), (7, 19, 20),
(8, 18, 20), (8, 19, 19), (9, 17, 20), (9, 18, 19), (10, 16, 20), (10, 17, 19), (10, 18, 18),
(11, 15, 20) and (11, 16, 19). Each check is `decide +kernel`, so that only the kernel evaluates the
certificate: with `rfl`, the elaborator would evaluate it first, and again to tag the theorem
`@[defeq]`.
-/

public section

namespace MathlibExt.Combinatorics.Additive.ThreeAPFreeValuesWanted
namespace CapSetDimFive.Internal

lemma cert5_p0 : checkGridsSymClamped 20 9 46 validLine4Clean [(6, 20, 20)]
  vl4Clean_sortedRows vl4Clean_rows 595076 cert5_46_wCnt cert5_46_wPC cert5_46_wQ cert5_46_wC =
  true := by decide +kernel

lemma cert5_p1 : checkGridsSymClamped 20 9 46 validLine4Clean [(7, 19, 20)]
  vl4Clean_sortedRows vl4Clean_rows 595076 cert5_46_wCnt cert5_46_wPC cert5_46_wQ cert5_46_wC =
  true := by decide +kernel

lemma cert5_p2 : checkGridsSymClamped 20 9 46 validLine4Clean [(8, 18, 20)]
  vl4Clean_sortedRows vl4Clean_rows 595076 cert5_46_wCnt cert5_46_wPC cert5_46_wQ cert5_46_wC =
  true := by decide +kernel

lemma cert5_p3 : checkGridsSymClamped 20 9 46 validLine4Clean [(8, 19, 19)]
  vl4Clean_sortedRows vl4Clean_rows 595076 cert5_46_wCnt cert5_46_wPC cert5_46_wQ cert5_46_wC =
  true := by decide +kernel

lemma cert5_p4 : checkGridsSymClamped 20 9 46 validLine4Clean [(9, 17, 20)]
  vl4Clean_sortedRows vl4Clean_rows 595076 cert5_46_wCnt cert5_46_wPC cert5_46_wQ cert5_46_wC =
  true := by decide +kernel

set_option maxHeartbeats 400000 in
-- Allow kernel reduction of this part of the finite certificate.
lemma cert5_p5 : checkGridsSymClamped 20 9 46 validLine4Clean [(9, 18, 19)]
  vl4Clean_sortedRows vl4Clean_rows 595076 cert5_46_wCnt cert5_46_wPC cert5_46_wQ cert5_46_wC =
  true := by decide +kernel

lemma cert5_p6 : checkGridsSymClamped 20 9 46 validLine4Clean [(10, 16, 20)]
  vl4Clean_sortedRows vl4Clean_rows 595076 cert5_46_wCnt cert5_46_wPC cert5_46_wQ cert5_46_wC =
  true := by decide +kernel

set_option maxHeartbeats 400000 in
-- Allow kernel reduction of this part of the finite certificate.
lemma cert5_p7 : checkGridsSymClamped 20 9 46 validLine4Clean [(10, 17, 19)]
  vl4Clean_sortedRows vl4Clean_rows 595076 cert5_46_wCnt cert5_46_wPC cert5_46_wQ cert5_46_wC =
  true := by decide +kernel

set_option maxHeartbeats 400000 in
-- Allow kernel reduction of this part of the finite certificate.
lemma cert5_p8 : checkGridsSymClamped 20 9 46 validLine4Clean [(10, 18, 18)]
  vl4Clean_sortedRows vl4Clean_rows 595076 cert5_46_wCnt cert5_46_wPC cert5_46_wQ cert5_46_wC =
  true := by decide +kernel

lemma cert5_p9 : checkGridsSymClamped 20 9 46 validLine4Clean [(11, 15, 20)]
  vl4Clean_sortedRows vl4Clean_rows 595076 cert5_46_wCnt cert5_46_wPC cert5_46_wQ cert5_46_wC =
  true := by decide +kernel

set_option maxHeartbeats 400000 in
-- Allow kernel reduction of this part of the finite certificate.
lemma cert5_p10 : checkGridsSymClamped 20 9 46 validLine4Clean [(11, 16, 19)]
  vl4Clean_sortedRows vl4Clean_rows 595076 cert5_46_wCnt cert5_46_wPC cert5_46_wQ cert5_46_wC =
  true := by decide +kernel

end CapSetDimFive.Internal

end MathlibExt.Combinatorics.Additive.ThreeAPFreeValuesWanted
