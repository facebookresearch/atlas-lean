/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DoubleExposureBurstMarginals
import Mathlib.Tactic

/-! # Calibration of an interval-flip channel from repeated exposure

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2 and corruption models, pp. 132–134. Vadhan measures the fraction of coordinates where words disagree. The independent burst experiment and finite reconstruction from sign means are derived here. -/

namespace DoubleExposureBurstMarginalsTest
open MathlibExt.InformationTheory.DoubleExposureBurstMarginals
example : box (fun i j ↦ if i=0 ∧ j=1 then 1/3 else 0) 1 2=1/3 := by
  norm_num [box,Finset.sum_range_succ]
end DoubleExposureBurstMarginalsTest
