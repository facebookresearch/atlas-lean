/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4.Action

namespace MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4Wanted.LawModel

attribute [local instance] commutatorElement

example (s v w : Q) : ⁅s,⁅(1 : Q),⁅v,w⁆⁆⁆ = trans 0 := by
  rw [nested, show Q.deg 1 = 0 by rfl]
  simp [bin, CharTwo.add_self_eq_zero]

example : parity 1 (Finsupp.single (0, DihedralGroup.sr 0) 1) = 0 := by
  rw [parity, Finsupp.linearCombination_single]
  decide +kernel

end MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4Wanted.LawModel
