/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SternBrocotRepresentation
import Mathlib.Tactic.NormNum

/-! # Tests for the Stern–Brocot root and its children -/

namespace MetaMathlibExt

-- Ties go right. The next comparison is with 2/3 and sends the path left.
example : sternBrocotRep (1 / 2) 0 = .R ∧ sternBrocotFrac (1 / 2) 1 = (2, 3) ∧
    sternBrocotRep (1 / 2) 1 = .L := by
  norm_num [sternBrocotRep, sternBrocotFrac, sternBrocotInterval, sternBrocotChoose,
    sternBrocotChild, natPairToReal, gapMediant]

example : sternBrocotFrac (1 / 3) 1 = (1, 3) := by
  norm_num [sternBrocotFrac, sternBrocotInterval, sternBrocotChoose, sternBrocotChild,
    natPairToReal, gapMediant]

end MetaMathlibExt
