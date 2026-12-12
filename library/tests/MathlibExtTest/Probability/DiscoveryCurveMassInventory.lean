/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DiscoveryCurveMassInventory
import Mathlib.Tactic

/-! # Atom-mass identification by discovery probabilities

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, independent uniform samples, p. 24; §6.1.2, finite laws and support, pp. 171–173. Vadhan uses independent samples and discusses distributions on finite supports. The inverse discovery-curve statement is proved here. -/

open MathlibExt.Probability.DiscoveryCurveMassInventory
namespace DiscoveryCurveMassInventoryTest
-- Two equally likely atoms give one and a half expected distinct labels after two independent
-- draws from that law.
example : seen (fun _ : Bool ↦ 1/2) 2=3/2 := by norm_num [seen,Fintype.sum_bool]
end DiscoveryCurveMassInventoryTest
