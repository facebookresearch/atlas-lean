/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EvenPseudoprimeSum.Envelope

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

open Real

example : scale 262144 ^ 8 = 1 := by norm_num [scale_pow]

example : coefficient 262143 ≤ 4 / 3 + 14 / 4 := coefficient_short (by decide)

example : coefficient 262144 ≤ 0.72 * log 262144 * scale 262144 := by
  simpa using coefficient_long (p := 262144) le_rfl

end MathlibExt.NumberTheory.EvenPseudoprimeSum
