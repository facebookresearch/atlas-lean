/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.LengthShellSlowdown
meta import MathlibExt.Complexity.LengthShellSlowdown

open ComplexityTheory.LengthShellSlowdown

-- The exceptional word contributes one to the mean but 16 to the mean square.
#guard time 4 0 = 16
#guard time 4 1 = 4
#guard mean 4 1 (time 4) = 19 / 4
#guard mean 4 2 (time 4) = 31
#guard mean 4 3 (time 4) = 316
-- At width zero there is just the exceptional word: the second moment is not strictly larger.
#guard mean 0 2 (time 0) = 1

example {x : ℝ} (hx : 0 ≤ x) (l : ℕ) :
    (x ^ 2) ^ (1 / ((3 : ℝ) * 2)) / l = x ^ (1 / (3 : ℝ)) / l :=
  root_slowdown hx (by norm_num) l (by decide)
