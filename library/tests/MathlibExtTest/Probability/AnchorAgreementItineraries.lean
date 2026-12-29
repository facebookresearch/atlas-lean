/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AnchorAgreementItineraries
import Mathlib.Tactic

/-! # Bias histories hidden by repeated anchor agreement

Source: the agreement recursion and the count of its compatible bias lists are defined and
proved here. -/

namespace AnchorAgreementItinerariesTest
open MathlibExt.Probability.AnchorAgreementItineraries

example : accepts (1/4) [-(1/2),1/2] 0 ∧ accepts (1/4) [1/2,-(1/2)] 0 := by
  constructor
  · refine ⟨1/2,?_,?_,?_,?_,?_⟩ <;> norm_num [accepts,Set.mem_Ioo]
  · refine ⟨-(1/2),?_,?_,?_,?_,?_⟩ <;> norm_num [accepts,Set.mem_Ioo]

end AnchorAgreementItinerariesTest
