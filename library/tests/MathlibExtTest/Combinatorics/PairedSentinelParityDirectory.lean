/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PairedSentinelParityDirectory
import Mathlib.Tactic

/-! # Jointly marked sentinel parity scans

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static bucket hashing, p. 67. Vadhan considers static hash buckets. The combined sentinel interventions and their calibration of a thinned parity directory are derived here. -/

namespace PairedSentinelParityDirectoryTest
open MathlibExt.Combinatorics.PairedSentinelParityDirectory

example : scans Polynomial.X (1/2) (1/2) 2 1 (1/2) = (2,7/4,13/8) := by norm_num [scans]

end PairedSentinelParityDirectoryTest
