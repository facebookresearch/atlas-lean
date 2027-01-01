/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRDistanceShared
public import CSLibExt.Complexity.NPComplete.TBRDistanceDefs

/-!
# Correctness of a TBR kernel output
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted

open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

/-- For phylogenetic trees `T`, `T′` on `m` taxa and a parameter `k`, the output
`(decided, answer, m₁, T₁, T₁′, k₁)` is correct if either `decided` holds and `answer` is true
exactly when `d_TBR(T, T′) ≤ k`, or `decided` does not hold, `T₁` and `T₁′` are unrooted binary
phylogenetic trees on `m₁` taxa, `k₁ ≤ k`, `d_TBR(T, T′) ≤ k` exactly when
`d_TBR(T₁, T₁′) ≤ k₁`, and `m₁ ≤ 9k − 8`, with subtraction truncated at zero. Unused components
impose no conditions. -/
def KernelOutputCorrect {m : ℕ} {T T' : TreeData}
    (hT : IsPhyloTree m T) (hT' : IsPhyloTree m T') (k : ℕ)
    (output : Bool × Bool × TBRDistanceInstance) : Prop :=
  let (decided, answer, m₁, T₁, T₁', k₁) := output
  if decided then
    answer = true ↔ tbrDist (toTree hT) (toTree hT') ≤ k
  else
    ∃ (hT₁ : IsPhyloTree m₁ T₁) (hT₁' : IsPhyloTree m₁ T₁'),
      k₁ ≤ k ∧
      (tbrDist (toTree hT) (toTree hT') ≤ k ↔
        tbrDist (toTree hT₁) (toTree hT₁') ≤ k₁) ∧
      m₁ ≤ 9 * k - 8

end WantedExt.Biology.TBRKernelWanted
