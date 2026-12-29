/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TernaryRetentionPrecompensation
import Mathlib.Tactic

/-! # Robust preparation of a ternary law under selective retention

Vadhan measures statistical difference by the maximum event discrepancy. This pre-retention design
question for a prescribed target is derived here.

Source: [Salil P. Vadhan, *Pseudorandomness* (§6.1.1, Definition 6.2, p.
169)][vadhan2012pseudorandomness]. -/

namespace TernaryRetentionPrecompensationTest
open MathlibExt.InformationTheory.TernaryRetentionPrecompensation

example : ¬safe (fun _ ↦ 1/3) (fun _ ↦ 1/3) (fun _ ↦ 1/3) 2 := by
  intro h; have t := (h.2.2 0 1 2 (by norm_num) (by norm_num)).1; norm_num at t

end TernaryRetentionPrecompensationTest
