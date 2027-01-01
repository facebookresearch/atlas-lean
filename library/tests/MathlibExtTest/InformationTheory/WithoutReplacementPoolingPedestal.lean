/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.WithoutReplacementPoolingPedestal
import Mathlib.Tactic

/-! # Without-replacement pool reads from a flat ticket source

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.2, flat sources, p. 173. Vadhan defines flat sources as uniform laws on subsets. The pooled distinct-ticket inverse and pedestal nuisance model are derived here. -/

namespace WithoutReplacementPoolingPedestalTest
open MathlibExt.InformationTheory.WithoutReplacementPoolingPedestal

example : report 1 2 3 1 2 0 0 0 1 0 1=26 := by norm_num [report]

end WithoutReplacementPoolingPedestalTest
