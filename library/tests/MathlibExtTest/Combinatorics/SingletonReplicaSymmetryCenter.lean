/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SingletonReplicaSymmetryCenter
import Mathlib.Tactic

/-! # Independent-replica singleton calibration

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.5, Problem 4.10(1), p. 126. Vadhan asks about unique neighbors of a vertex set. The per-vertex replica experiment, hidden efficiency and simultaneous inventory inverse are derived here. -/

namespace SingletonReplicaSymmetryCenterTest
open MathlibExt.Combinatorics.SingletonReplicaSymmetryCenter

example : (scans (1+Polynomial.X) (1/2) 1).1.eval 1=3/4 := by norm_num [scans]

end SingletonReplicaSymmetryCenterTest
