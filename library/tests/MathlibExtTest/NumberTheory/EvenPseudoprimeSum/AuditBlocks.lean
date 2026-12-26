/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EvenPseudoprimeSum.AuditBlocks

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

example : Mid.audit 0 9 = (0, 0) := by decide +kernel

example : Mid.hit 7 3 = 47619047620 := by decide

example : Mid.check 23 11 1 = Mid.hit 23 11 := by decide

example : (Mid.audit 0 18).1 < 271000000 := by
  rw [Mid.midTotal]
  decide

end MathlibExt.NumberTheory.EvenPseudoprimeSum
