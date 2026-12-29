/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.GroupedApprovalCatchup
import Mathlib.Tactic

open MathlibExt.GameTheory.GroupedApprovalCatchup

-- Two groups can use the same three ballots, although their deficit totals add to six.
example : ∃ v : Bool → List Unit, Legal 3 v ∧ ∀ g i, 4 + (3 - (v g).count i) + 1 ≤ 2 + 3 := by
  apply (feasible 2 1 3 (fun (_ : Bool) (_ : Unit) => 4)).2; intro g; decide
