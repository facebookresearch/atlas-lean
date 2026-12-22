/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ErasureProductMinimax

open scoped ENNReal

-- The exhibited two-copy guarantee is strictly below the unit sum of single-copy risks.
example := InformationTheory.erasure_product_minimax.2.trans_lt
  (show (3 : ℝ≥0∞) / 4 < 1 by
    apply (ENNReal.toReal_lt_toReal (by finiteness) ENNReal.one_ne_top).mp
    norm_num [ENNReal.toReal_div])
