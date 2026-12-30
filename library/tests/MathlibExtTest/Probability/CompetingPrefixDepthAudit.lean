/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CompetingPrefixDepthAudit
import Mathlib.Tactic

/-! # Named leaf probes for competing levels of conditional-mean defects

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.4, conditional prefix means, pp. 59–60. Vadhan resolves conditional expectations along prefixes of fair bits. The competing-depth defect model and optimal leaf audit are derived here. -/

namespace CompetingPrefixDepthAuditTest
open MathlibExt.Probability.CompetingPrefixDepthAudit

example : resolves (fun _ : Bool ↦ ()) (fun _ ↦ 1) Finset.univ {false} := by
  apply ((minimum (fun _ : Bool ↦ ()) (by intro i; exact ⟨false,Subsingleton.elim ..⟩)
    (fun _ ↦ 1) (by norm_num)).1 _ _).mpr
  decide

end CompetingPrefixDepthAuditTest
