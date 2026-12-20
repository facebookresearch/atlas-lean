/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.BalanceValueMetaconcept

/-!
# Balance value metaconcept checks

The cherry, a root with two leaves, has the balance value sequence `[0]`, and the metaconcept
takes the value `f 0` on it and `0` on a single leaf.
-/

namespace DomainsTest.Biology.Phylogenetics.BalanceValueMetaconcept

open WantedExt.Biology.BalanceValueMetaconceptWanted MathlibExt.Biology.Phylogenetics.TreeCount
open scoped NNReal

/-- The cherry has the balance value sequence `[0]`. -/
example : balanceValueSequence (.node (.leaf ()) (.leaf ())) = [0] := by
  simp [balanceValueSequence, PlaneTree.balanceValues, PlaneTree.leaves, Multiset.sort_singleton]

/-- The metaconcept statistic `balanceValueMetaconcept.choose f` takes the value `f 0` on the
cherry and `0` on a single leaf. -/
example (f : ℝ≥0 → ℝ) :
    balanceValueMetaconcept.choose f (.node (.leaf ()) (.leaf ())) = f 0 ∧
      balanceValueMetaconcept.choose f (.leaf ()) = 0 := by
  obtain ⟨h, -, h₁⟩ := balanceValueMetaconcept.choose_spec
  refine ⟨?_, ((h₁ (.leaf ()) (by simp [PlaneTree.leaves])).2 f)⟩
  obtain ⟨-, -, -, hΦ⟩ := h 2 (.node (.leaf ()) (.leaf ())) (by norm_num)
    (by simp [PlaneTree.leaves])
  rw [(hΦ f).1]
  simp [PlaneTree.balanceValues, PlaneTree.leaves]

end DomainsTest.Biology.Phylogenetics.BalanceValueMetaconcept
