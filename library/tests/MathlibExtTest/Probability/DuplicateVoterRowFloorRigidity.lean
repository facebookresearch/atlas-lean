/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DuplicateVoterRowFloorRigidity
import Mathlib.Tactic

/-!
# Majority calibration on repeated-voter rows (tests)

## References

* [S. P. Vadhan, *Pseudorandomness* (§2.2.3, pp. 22–23)][vadhan2012pseudorandomness]
-/

namespace DuplicateVoterRowFloorRigidityTest
open MathlibExt.Probability.DuplicateVoterRowFloorRigidity

example : meter (1/3) (3/4) 9 2=6 := by norm_num [meter]

end DuplicateVoterRowFloorRigidityTest
