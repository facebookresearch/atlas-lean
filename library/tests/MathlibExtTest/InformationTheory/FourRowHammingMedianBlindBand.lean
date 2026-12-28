/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FourRowHammingMedianBlindBand
import Mathlib.Tactic

/-! # Median mismatch hidden from all three-row histograms

Vadhan counts the fraction of unequal word symbols. Here column inventories are weighted and
mismatch counts are optimized independently at each site.

Source: [Salil P. Vadhan, *Pseudorandomness* (§5.1, Definition 5.2, p.
133)][vadhan2012pseudorandomness]. -/

namespace FourRowHammingMedianBlindBandTest
open MathlibExt.InformationTheory.FourRowHammingMedianBlindBand

example : loss 1 1 1 1 (fun _ _ _ _ ↦ 1) = 20 := by
  norm_num [loss,Fintype.sum_bool]

end FourRowHammingMedianBlindBandTest
