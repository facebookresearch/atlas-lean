/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Combinatorics.RandomThreeSatHajiaghayiSorkinLowerBound

/-!
# The random 3-SAT lower cutoff in the proper-clause model
-/

namespace CSLibExtTest.RandomThreeSat.LowerBound

open CSLibExt.Combinatorics.RandomThreeSat Filter Topology
open MathlibExt.Combinatorics.RandomThreeSatWanted

example : IsLowerCutoff (352 / 100 : ℝ) := hajiaghayiSorkinLowerBound_wanted

-- This density is strictly above 3.51 and strictly below the certified cutoff.
example : Tendsto (fun n : ℕ => satProb n ⌊(3519 / 1000 : ℝ) * n⌋₊) atTop (𝓝 1) :=
  hajiaghayiSorkinLowerBound_wanted _ (by norm_num)

end CSLibExtTest.RandomThreeSat.LowerBound
