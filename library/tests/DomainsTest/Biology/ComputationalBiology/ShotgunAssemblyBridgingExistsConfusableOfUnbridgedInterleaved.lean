/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.ShotgunAssemblyBridgingExistsConfusableOfUnbridgedInterleaved

/-!
# Tests for the unbridged interleaved repeats theorem

The sequence `[5, 1, 6, 2, 7, 1, 8, 2, 9]` carries the interleaved pair of maximal repeats `[1]`
at `1, 5` and `[2]` at `3, 7`. At read length `3` the reads starting at `0, 2, 4, 6` would bridge
a copy; the reads starting at `1, 3, 5` bridge none, so some other sequence of length `9` carries
the same three reads. With the gaps `[6]` and `[8]` exchanged, `[5, 1, 8, 2, 7, 1, 6, 2, 9]` is
such a sequence. The general form also applies at read length `1`, where no copy is ever bridged,
and to the empty repeat `[]` at `1, 6` together with `[2]` at `3, 7`.
-/

namespace DomainsTest.Biology.ComputationalBiology.UnbridgedInterleaved

open Domains.Biology.ComputationalBiology.ShotgunAssemblyUkkonen
open Domains.Biology.ComputationalBiology.UniqueLmerAbundance (lmer)
open WantedExt.Biology.ComputationalBiology.ShotgunAssemblyBridgingWanted

-- The two repeats form an interleaved pair of maximal repeats with disjoint copies.
example : IsInterleavedRepeatPair [5, 1, 6, 2, 7, 1, 8, 2, 9] [1] [2] 1 3 5 7 := by decide

-- At read length `3` the read starting just before a copy bridges it.
example : IsBridged 3 [0, 2, 4, 6] 1 1 ∧ IsBridged 3 [0, 2, 4, 6] 3 1 ∧
    IsBridged 3 [0, 2, 4, 6] 5 1 ∧ IsBridged 3 [0, 2, 4, 6] 7 1 := by decide

-- The reads starting at `1`, `3` and `5` bridge no copy, so a confusable sequence exists.
example : ∃ s' : List ℕ, s' ≠ [5, 1, 6, 2, 7, 1, 8, 2, 9] ∧ s'.length = 9 ∧
    ∃ T' : List ℕ, T'.length = 3 ∧ (∀ t' ∈ T', t' + 3 ≤ s'.length) ∧
      T'.map (fun t => lmer 3 s' t) = [[1, 6, 2], [2, 7, 1], [1, 8, 2]] := by
  obtain ⟨s', hne, hlen, T', hT', hbound, hreads⟩ :=
    exists_confusable_of_unbridged_interleaved (s := [5, 1, 6, 2, 7, 1, 8, 2, 9]) (A := [1])
      (B := [2]) (L := 3) (t₁ := 1) (t₂ := 3) (t₃ := 5) (t₄ := 7) [1, 3, 5] (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
  exact ⟨s', hne, hlen, T', hT', hbound, hreads.trans (by decide)⟩

-- The exchanged sequence carries the same three reads, at the starts `5`, `3` and `1`.
example : [5, 3, 1].map (fun t => lmer 3 [5, 1, 8, 2, 7, 1, 6, 2, 9] t) =
    [1, 3, 5].map (fun t => lmer 3 [5, 1, 6, 2, 7, 1, 8, 2, 9] t) := by decide

-- Read length `1`, outside `2 ≤ L`: no copy is bridged, so every read position qualifies.
example : ∃ s' : List ℕ, s' ≠ [5, 1, 6, 2, 7, 1, 8, 2, 9] ∧ s'.length = 9 ∧
    ∃ T' : List ℕ, T'.length = 9 ∧ (∀ t' ∈ T', t' + 1 ≤ s'.length) ∧
      T'.map (fun t => lmer 1 s' t) = (List.range 9).map
        (fun t => lmer 1 [5, 1, 6, 2, 7, 1, 8, 2, 9] t) :=
  exists_confusable_of_unbridged_interleaved_of_ne_nil (s := [5, 1, 6, 2, 7, 1, 8, 2, 9])
    (A := [1]) (B := [2]) (L := 1) (t₁ := 1) (t₂ := 3) (t₃ := 5) (t₄ := 7) (List.range 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

-- The empty repeat, outside `A ≠ []`: `[]` at `1, 6` and `[2]` at `3, 7` are interleaved, and at
-- read length `2` the starts avoiding `0` and `5` bridge no copy.
example : IsInterleavedRepeatPair [5, 1, 6, 2, 7, 1, 8, 2, 9] [] [2] 1 3 6 7 := by decide

example : ∃ s' : List ℕ, s' ≠ [5, 1, 6, 2, 7, 1, 8, 2, 9] ∧ s'.length = 9 ∧
    ∃ T' : List ℕ, T'.length = 6 ∧ (∀ t' ∈ T', t' + 2 ≤ s'.length) ∧
      T'.map (fun t => lmer 2 s' t) = [[1, 6], [6, 2], [2, 7], [7, 1], [8, 2], [2, 9]] := by
  obtain ⟨s', hne, hlen, T', hT', hbound, hreads⟩ :=
    exists_confusable_of_unbridged_interleaved_of_ne_nil (s := [5, 1, 6, 2, 7, 1, 8, 2, 9])
      (A := []) (B := [2]) (L := 2) (t₁ := 1) (t₂ := 3) (t₃ := 6) (t₄ := 7) [1, 2, 3, 4, 6, 7]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨s', hne, hlen, T', hT', hbound, hreads.trans (by decide)⟩

end DomainsTest.Biology.ComputationalBiology.UnbridgedInterleaved
