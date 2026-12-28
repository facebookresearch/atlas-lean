/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CompetingPrefixDepthAudit
import Mathlib.Tactic

/-!
# Tests for named leaf probes for competing levels of conditional-mean defects

## References

* [S. P. Vadhan, *Pseudorandomness* (§3.4, pp. 59–60)][vadhan2012pseudorandomness]
-/

namespace CompetingPrefixDepthAuditTest
open MathlibExt.Probability.CompetingPrefixDepthAudit

example : resolves (fun _ : Bool ↦ ()) (fun _ ↦ 1) Finset.univ {false} := by
  apply ((minimum (fun _ : Bool ↦ ()) (by intro i; exact ⟨false,Subsingleton.elim ..⟩)
    (fun _ ↦ 1) (by norm_num)).1 _ _).mpr
  decide

end CompetingPrefixDepthAuditTest
