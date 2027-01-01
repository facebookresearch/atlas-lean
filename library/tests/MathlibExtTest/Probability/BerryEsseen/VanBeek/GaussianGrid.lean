/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BerryEsseen.VanBeek.GaussianGrid

/-!
On the two-cell grid the only interior sample is the midpoint.
-/

namespace BerryEsseen.VanBeek

example {T : ℝ} (ht : 0 < T) :
    T * moment (T / 2) ≤ 11 / 5 * 2 + 2 * T ^ 3 := by
  simpa [show Finset.Ico 1 2 = ({1} : Finset ℕ) by decide, ← mul_div_assoc] using
    grid_moment ht (by decide : 0 < 2)

end BerryEsseen.VanBeek
