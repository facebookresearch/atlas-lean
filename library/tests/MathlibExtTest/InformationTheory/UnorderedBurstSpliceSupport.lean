/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UnorderedBurstSpliceSupport
import Mathlib.Tactic

/-! # Recovery of aligned flanks from unordered burst splices

Vadhan defines Hamming distance as a fraction of differing coordinates. The set-valued
contiguous-deletion model and its orientation test are derived here.

Source: [Salil P. Vadhan, *Pseudorandomness* (§5.1, Definition 5.2, p.
133)][vadhan2012pseudorandomness]. -/

namespace UnorderedBurstSpliceSupportTest
open MathlibExt.InformationTheory.UnorderedBurstSpliceSupport

example : splice (fun _ : Fin 3 ↦ true) (fun _ ↦ false) 1 0 = true ∧
    splice (fun _ : Fin 3 ↦ true) (fun _ ↦ false) 1 1 = false := by decide

end UnorderedBurstSpliceSupportTest
