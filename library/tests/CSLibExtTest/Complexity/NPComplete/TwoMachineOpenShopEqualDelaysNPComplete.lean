/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoMachineOpenShopEqualDelaysNPComplete

/-!
# Tests for the NP-completeness of TWO-MACHINE OPEN SHOP WITH EQUAL DELAYS

The theorem gives NP-completeness in both of the library's forms, and NP-hardness.
-/

namespace CSLibExtTest.Complexity.NPComplete.TwoMachineOpenShopEqualDelaysNPComplete

open MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopEqualDelays

example : MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete
    twoMachineOpenShopEqualDelaysDec :=
  twoMachineOpenShopEqualDelays_npComplete

example : Cslib.Complexity.NPComplete twoMachineOpenShopEqualDelaysDec :=
  twoMachineOpenShopEqualDelays_npComplete

example : Cslib.Complexity.NPHard twoMachineOpenShopEqualDelaysDec :=
  twoMachineOpenShopEqualDelays_npComplete.2

end CSLibExtTest.Complexity.NPComplete.TwoMachineOpenShopEqualDelaysNPComplete
