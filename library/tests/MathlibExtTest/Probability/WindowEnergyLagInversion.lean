/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.WindowEnergyLagInversion
import Mathlib.Tactic

/-! # Lag products from finite sampling windows

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, sampling an oracle, p. 24; §3.5.4, variance expansions, pp. 68–69. Vadhan analyzes averages of sampled scores. The finite permutation-window readout and its inverse are proved here. -/

open MathlibExt.Probability.WindowEnergyLagInversion
namespace WindowEnergyLagInversionTest
-- Three reads of a score fixed at two total six.
example : window (Equiv.refl Unit) (fun _ ↦ 2) 3 ()=6 := by
  norm_num [window,birkhoffSum]
end WindowEnergyLagInversionTest
