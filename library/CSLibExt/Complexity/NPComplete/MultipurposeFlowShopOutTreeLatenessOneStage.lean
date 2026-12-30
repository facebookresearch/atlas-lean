/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MultipurposeFlowShopOutTreeLatenessDefs

/-!
# One-stage outputs of the out-tree lateness reduction

The output restriction lets other scheduling problems use the reduction without having to
simulate a flow shop with several stages.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopOutTreeLateness

/-- **One-stage out-tree lateness outputs.** The string is empty or encodes a well-formed
out-tree instance with one stage admitting all `m > 0` machines, due dates encoded as `(d, 0)`,
and lateness bound `(0, 0)`. -/
@[expose] public def OneStageOutput (x : List Bool) : Prop :=
  x = [] ∨ ∃ (m : ℕ) (dates arcs : List (ℕ × ℕ)),
    let i : MultipurposeFlowShopOutTreeLatenessInstance := (m, [List.range m], dates, arcs, 0, 0)
    0 < m ∧ (∀ d ∈ dates, d.2 = 0) ∧ WellFormed i ∧ x = BitstringEncoding.bitEncode i

end MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopOutTreeLateness
