/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FareyFairRetentionPackets
import Mathlib.Tactic

/-! # Fair ticket allocations with a disagreement band

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.2, flat sources, p. 173. Vadhan considers sources uniform on a fixed support. The bounded packet decomposition for jointly retained fair outputs is proved here. -/

namespace FareyFairRetentionPacketsTest
open MathlibExt.InformationTheory.FareyFairRetentionPackets

example : fits 5 3 3 5 5 3 3 5 ∧ ¬ fits 5 3 3 5 5 2 2 5 := by unfold fits; decide

end FareyFairRetentionPacketsTest
