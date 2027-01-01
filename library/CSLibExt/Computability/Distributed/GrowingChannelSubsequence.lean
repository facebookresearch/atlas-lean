/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Distributed.CyclicSubsequenceCancellation

/-!
# A subsequence bound for a growing channel word

If `z₁` is a subsequence of `z₂`, and `x ++ z₂` can be obtained by deleting letters from
`z₁ ++ y`, some rotation of `x` can be obtained by deleting letters from `y`.
-/

public section

namespace Cslib.Distributed.LossyChannelSystems

open WantedExt.Biology.DeBruijnExtensionWanted (CircularSubsequence)

/-- Let `x`, `y`, `z₁` and `z₂` be words over a finite alphabet, allowing empty words; a subsequence
need not be contiguous. If `z₁` is a subsequence of `z₂` and `x ++ z₂` is a subsequence of
`z₁ ++ y`, there are words `u` and `v` such that `x = u ++ v` and `v ++ u` is a subsequence of `y`.
In particular, `x` is a circular subsequence of `y`.

Source: [P. A. Abdulla and B. Jonsson, *Undecidable verification problems for programs with
unreliable channels* (revised research report, 1996, §4.1, pp. 9–10,
Corollary 4.3)][abdullaJonsson1996unreliableReport] (not read; unverified). -/
theorem circularSubsequence_of_sublist_of_append_sublist {α : Type*} [Finite α]
    {x y z₁ z₂ : List α} (hz : z₁.Sublist z₂) (h : (x ++ z₂).Sublist (z₁ ++ y)) :
    CircularSubsequence x y ∧ ∃ u v, x = u ++ v ∧ (v ++ u).Sublist y :=
  circularSubsequence_of_append_sublist ((hz.append_left x).trans h)

end Cslib.Distributed.LossyChannelSystems
