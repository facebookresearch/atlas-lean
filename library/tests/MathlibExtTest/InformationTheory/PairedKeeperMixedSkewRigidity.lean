/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PairedKeeperMixedSkewRigidity
import Mathlib.Tactic

/-!
# Noisy readouts of one survivor per ticket pair (tests)

## References

* [S. P. Vadhan, *Pseudorandomness* (§6.1.2, p. 173)][vadhan2012pseudorandomness]
-/

namespace PairedKeeperMixedSkewRigidityTest
open MathlibExt.InformationTheory.PairedKeeperMixedSkewRigidity

example : registers Bool.not (fun _ ↦ 1/2) (fun b ↦ if b then 4 else 1) false true=
    registers Bool.not (fun _ ↦ 1/2) (fun _ ↦ 2) false true := by norm_num [registers]

end PairedKeeperMixedSkewRigidityTest
