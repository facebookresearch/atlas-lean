/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DisjointThreeSiteAffineGains
import Mathlib.Tactic

/-! # Affine calibration private to each evaluation triple

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14, p. 139. Vadhan writes codewords as polynomial evaluations. The real three-site projective measurement and the shape recovery are derived here. -/

namespace DisjointThreeSiteAffineGainsTest
open MathlibExt.InformationTheory.DisjointThreeSiteAffineGains

open Polynomial

example : aligned X (C 2*X+C 3) 0 2 5 := by norm_num [aligned]

end DisjointThreeSiteAffineGainsTest
