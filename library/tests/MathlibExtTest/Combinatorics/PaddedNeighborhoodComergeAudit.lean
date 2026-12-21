/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PaddedNeighborhoodComergeAudit
import Mathlib.Tactic

/-! # Calibrating noisy joint neighborhood losses under a vertex merge

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.1.1, bipartite neighborhoods and vertex expansion, pp. 81–82. Vadhan counts the distinct neighbors of left sets. The common-merge experiment, reserved vertices and calibration are derived here. -/

namespace PaddedNeighborhoodComergeAuditTest
open MathlibExt.Combinatorics.PaddedNeighborhoodComergeAudit
example : flag 12 3 (1/4) (1/2) = 1/2 := by norm_num [flag]
end PaddedNeighborhoodComergeAuditTest
