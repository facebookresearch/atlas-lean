/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.ShotgunAssemblyBridgingExistsConfusableOfUnbridgedTripleRepeat
import Domains.Biology.ComputationalBiology.ShotgunAssemblyUkkonen
import Domains.Biology.ComputationalBiology.UniqueLmerAbundance
import CSLibExt.Algorithms.Lean.StringMatching.Basic
import CSLibExt.Bioinformatics.Indexing.MaximalRepeats

/-!
# Tests for the unbridged triple repeat theorem

The sequence `[0,1,2,3,1,2,4,5,1,2,6]` carries the triple repeat `[1,2]` at `1, 4, 8`
with gaps `[3]` and `[4,5]`. At read length `3` over every starting position the reads hit
all six mapping regions; at read length `4` bridging becomes possible (starts `0, 3, 7`
bridge the three copies) and the listed starts avoid it. Both instances check the exact
expected reads, the length `11`, and the read count.
-/

namespace DomainsTest.Biology.ComputationalBiology.ShotgunAssemblyBridgingExistsConfusableOfUnbridgedTripleRepeat

open Domains.Biology.ComputationalBiology.ShotgunAssemblyUkkonen
open Domains.Biology.ComputationalBiology.UniqueLmerAbundance (lmer)
open Cslib.Algorithms.Lean.StringMatching
open Cslib.Bioinformatics.Indexing.MaximalRepeats
open Domains.Biology.ComputationalBiology.ShotgunAssemblyBridgingExistsConfusableOfUnbridgedTripleRepeat

/-- Test sequence carrying `[1,2]` at `1, 4, 8`. -/
private def testSeq : List ℕ := [0, 1, 2, 3, 1, 2, 4, 5, 1, 2, 6]

/-- Test repeat. -/
private def testA : List ℕ := [1, 2]

private theorem testA_ne : testA ≠ [] := by decide

private theorem testH : IsTripleRepeat testSeq testA 1 4 8 :=
  ⟨⟨by decide, [3, 1, 2, 4, 5, 1, 2, 6], rfl⟩,
   ⟨by decide, [4, 5, 1, 2, 6], rfl⟩,
   ⟨by decide, [6], rfl⟩,
   by decide, by decide, by decide, by decide, by decide⟩

private theorem testHr : rightChar testSeq testA 1 ≠ rightChar testSeq testA 4 := by decide

private theorem testT3_bound :
    ∀ t ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List ℕ), t + 3 ≤ testSeq.length := by
  have hslen : testSeq.length = 11 := rfl
  simp only [hslen]
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

private theorem testT3_hb1 :
    ¬ IsBridged 3 ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List ℕ) 1 2 := by
  unfold IsBridged
  rintro ⟨t, ht, hlt, hbr⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

private theorem testT3_hb2 :
    ¬ IsBridged 3 ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List ℕ) 4 2 := by
  unfold IsBridged
  rintro ⟨t, ht, hlt, hbr⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

private theorem testT3_hb3 :
    ¬ IsBridged 3 ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List ℕ) 8 2 := by
  unfold IsBridged
  rintro ⟨t, ht, hlt, hbr⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

/-- Length-3 reads over every starting position are preserved exactly. -/
example : ∃ s' : List ℕ, s' ≠ testSeq ∧ s'.length = 11 ∧
    ∃ T' : List ℕ, T'.length = 9 ∧
      T'.map (fun t => lmer 3 s' t)
        = [[0, 1, 2], [1, 2, 3], [2, 3, 1], [3, 1, 2], [1, 2, 4], [2, 4, 5], [4, 5, 1],
          [5, 1, 2], [1, 2, 6]] := by
  obtain ⟨s', hne, hlen, T', htlen, -, hreads⟩ :=
    @exists_confusable_of_unbridged_tripleRepeat ℕ testSeq testA 3 1 4 8
      [0, 1, 2, 3, 4, 5, 6, 7, 8] (by decide) testT3_bound testA_ne testH testHr
      testT3_hb1 testT3_hb2 testT3_hb3
  refine ⟨s', hne, ?_, T', ?_, ?_⟩
  · rw [hlen]; rfl
  · rw [htlen]; rfl
  · rw [hreads]; rfl

private theorem testT4_bound :
    ∀ t ∈ ([1, 2, 4, 5, 6] : List ℕ), t + 4 ≤ testSeq.length := by
  have hslen : testSeq.length = 11 := rfl
  simp only [hslen]
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl <;> omega

private theorem testT4_hb1 : ¬ IsBridged 4 ([1, 2, 4, 5, 6] : List ℕ) 1 2 := by
  unfold IsBridged
  rintro ⟨t, ht, hlt, hbr⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl <;> omega

private theorem testT4_hb2 : ¬ IsBridged 4 ([1, 2, 4, 5, 6] : List ℕ) 4 2 := by
  unfold IsBridged
  rintro ⟨t, ht, hlt, hbr⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl <;> omega

private theorem testT4_hb3 : ¬ IsBridged 4 ([1, 2, 4, 5, 6] : List ℕ) 8 2 := by
  unfold IsBridged
  rintro ⟨t, ht, hlt, hbr⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl <;> omega

/-- Length-4 reads avoiding the bridging starts are preserved exactly. -/
example : ∃ s' : List ℕ, s' ≠ testSeq ∧ s'.length = 11 ∧
    ∃ T' : List ℕ, T'.length = 5 ∧
      T'.map (fun t => lmer 4 s' t)
        = [[1, 2, 3, 1], [2, 3, 1, 2], [1, 2, 4, 5], [2, 4, 5, 1], [4, 5, 1, 2]] := by
  obtain ⟨s', hne, hlen, T', htlen, -, hreads⟩ :=
    @exists_confusable_of_unbridged_tripleRepeat ℕ testSeq testA 4 1 4 8
      [1, 2, 4, 5, 6] (by decide) testT4_bound testA_ne testH testHr
      testT4_hb1 testT4_hb2 testT4_hb3
  refine ⟨s', hne, ?_, T', ?_, ?_⟩
  · rw [hlen]; rfl
  · rw [htlen]; rfl
  · rw [hreads]; rfl

/-- At length 4 the first copy can be bridged, so unbridgedness is substantive. -/
example : IsBridged 4 [0] 1 2 := ⟨0, by decide, by decide, by decide⟩

/-- At length 4 the second copy can be bridged. -/
example : IsBridged 4 [3] 4 2 := ⟨3, by decide, by decide, by decide⟩

/-- At length 4 the third copy can be bridged. -/
example : IsBridged 4 [7] 8 2 := ⟨7, by decide, by decide, by decide⟩

end DomainsTest.Biology.ComputationalBiology.ShotgunAssemblyBridgingExistsConfusableOfUnbridgedTripleRepeat
