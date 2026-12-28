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

Vadhan writes codewords as polynomial evaluations. The real three-site projective measurement and
the shape recovery are derived here.

Source: [Salil P. Vadhan, *Pseudorandomness* (§5.1, Construction 5.14, p.
139)][vadhan2012pseudorandomness]. -/

namespace DisjointThreeSiteAffineGainsTest
open MathlibExt.InformationTheory.DisjointThreeSiteAffineGains

open Polynomial

example : aligned X (C 2*X+C 3) 0 2 5 := by norm_num [aligned]

end DisjointThreeSiteAffineGainsTest
