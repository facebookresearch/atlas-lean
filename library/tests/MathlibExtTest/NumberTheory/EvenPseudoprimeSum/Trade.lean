/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EvenPseudoprimeSum.Trade

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

open Real

example : errorTerm 768 = 1 / 768 := by norm_num [errorTerm]

example : errorTerm 769 = 1536 * √1536 / (4 * 769 ^ 2 * √769) := by
  norm_num [errorTerm]

example : 1 / ((1 : ℝ) ^ 7 * 3) ≤ 1 / (1536 * 1 ^ 11) + errorTerm 3 := by
  simpa using trade (t := 1) (l := 3) le_rfl (by decide)

end MathlibExt.NumberTheory.EvenPseudoprimeSum
