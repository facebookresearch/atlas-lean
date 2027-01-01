/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.BlockBound

/-! # Two disjoint coordinate sets -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments

example {F G : ℝ → ℂ} (hf : BlockBound {2} 2 1 F) (hg : BlockBound {3} 3 1 G) :
    BlockBound {2, 3} 5 2 (fun t => F t * G t) := by
  have h := hf.mul hg (by decide)
  norm_num at h
  exact h

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
