/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PuncturedSecantVoteMargin
import Mathlib.Tactic

/-! # Paired extrapolation votes on a punctured line

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.5, line interpolation and correction, pp. 246–248. Vadhan interpolates restrictions to correct values on a line. The degree-one pair voting counts and the rival margin are proved here. -/

namespace PuncturedSecantVoteMarginTest
open MathlibExt.InformationTheory.PuncturedSecantVoteMargin
example : votes ({1,2,3} : Finset ℚ) (fun x ↦ 2*x+3) 3=6 := by
  norm_num [votes,Finset.sum_insert,Finset.filter_insert,Finset.filter_singleton]
end PuncturedSecantVoteMarginTest
