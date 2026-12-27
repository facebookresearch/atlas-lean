/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.NielsenLengths.Certificate

/-!
# Triangular contractions and reduced basis checks

Exercise zero padding, distinct row labels, cancellation of
two equal keys, rejection of an incorrect term, and the number and total
absolute weight of the collected coefficients of the antisymmetric block.
-/

namespace MathlibExt.NielsenLengths

example : contraction [([1, -2], true), ([3], false)] =
    [(5, true, true), (6, true, false), (9, false, false)] := by decide

example : collect [(5, 2), (1, 1), (-5, 2)] = [(1, 1), (0, 2)] := by decide

example : Odd.check [(1, [])] [16000000] = false := by decide +kernel

example : Odd.check [(1, [])] [] = false := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
example : Odd.coefficients.length = 382 ∧
    (Odd.coefficients.map fun a => a.1.natAbs).sum = 103133778042864515200 := by decide +kernel

end MathlibExt.NielsenLengths
