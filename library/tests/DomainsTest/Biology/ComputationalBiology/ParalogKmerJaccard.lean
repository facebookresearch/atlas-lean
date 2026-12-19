/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.ParalogKmerJaccard
import Mathlib.Tactic.NormNum

/-!
# Tests for the ordered Jaccard index of the k-mer sets of two paralogs

Concrete positive and negative examples for every definition of
`Domains.Biology.ComputationalBiology.ParalogKmerJaccard`, over a four-letter alphabet with
`k = 2`, from the ancestor `ACGT`:

* the paralogs `ACGA` (a substitution) and `TACGT` (an insertion in front) share only unmutated
  ancestral `2`-mers, and their ordered and classical Jaccard indices are both `2/5`;
* the paralogs `ACGA` and `GACGT` share the mutated `2`-mer `GA` at crossing positions, so their
  ordered index `1/2` is below their Jaccard index `3/4`;
* from the ancestor `ACGTA`, the paralogs `ACGAC` and `ACACA` share only the unmutated `2`-mer
  `AC`, which repeats in both, and their ordered index `1/2` exceeds their Jaccard index `1/4`;
* deleting the `C` of `AC` and inserting a new `C` gives `AC` again, whose shared `2`-mer `AC` is
  not an unmutated copy because its second letter no longer descends from the ancestor.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.ParalogKmerJaccard

open Cslib.Bioinformatics.Assembly.DeBruijn (kmers)
open MetaMathlibExt.OrderedJaccard
open Domains.Biology.ComputationalBiology.ParalogKmerJaccard
open Domains.Biology.ComputationalBiology.ParalogKmerJaccard.PointEdit

/-- Nucleotides for the examples. -/
inductive Nuc where
  | A
  | C
  | G
  | T
  deriving DecidableEq

open Nuc

local notation "anc" => ([A, C, G, T] : List Nuc)
local notation "pos₁" => applyAll [substitute 3 A] anc
local notation "pos₂" => applyAll [insert 0 T] anc
local notation "cross₂" => applyAll [insert 0 G] anc
local notation "rep₀" => ([A, C, G, T, A] : List Nuc)
local notation "rep₁" => applyAll [substitute 3 A, substitute 4 C] rep₀
local notation "rep₂" => applyAll [substitute 2 A, substitute 3 C] rep₀

/-! ### `PointEdit.apply` -/

example : (substitute 1 G).apply [A, C, T] = [A, G, T] := by decide

example : (substitute 3 G).apply [A, C, T] = [A, C, T] := by decide

example : (insert 1 G).apply [A, C, T] = [A, G, C, T] := by decide

example : (insert 1 G).apply [A, C, T] ≠ [A, C, G, T] := by decide

example : (insert 3 G).apply [A, C, T] = [A, C, T, G] := by decide

example : (insert 4 G).apply [A, C, T] = [A, C, T] := by decide

example : (delete 1 : PointEdit Nuc).apply [A, C, T] = [A, T] := by decide

example : (delete 3 : PointEdit Nuc).apply [A, C, T] = [A, C, T] := by decide

/-! ### `PointEdit.track` -/

example : (substitute 1 G).track 1 = some 1 := by decide

example : (insert 1 G).track 0 = some 0 := by decide

example : (insert 1 G).track 1 = some 2 := by decide

example : (insert 1 G).track 1 ≠ some 1 := by decide

example : (delete 1 : PointEdit Nuc).track 0 = some 0 := by decide

example : (delete 1 : PointEdit Nuc).track 1 = none := by decide

example : (delete 1 : PointEdit Nuc).track 2 = some 1 := by decide

-- The position map moves letters: the `C` at position `1` of `ACT` is at position `2` after
-- inserting `G` at position `1`.
example : ((insert 1 G).apply [A, C, T])[2]? = [A, C, T][1]? :=
  getElem?_apply_of_track _ _ (by decide) (fun _ h => by cases h)

/-! ### `applyAll` -/

example : applyAll [insert 0 G, delete 0] [A] = [A] := by decide

example : applyAll [delete 0, insert 0 G] [A] = [G] := by decide

example : applyAll ([] : List (PointEdit Nuc)) [A, C] = [A, C] := by decide

example : pos₁ = [A, C, G, A] := by decide

example : pos₂ = [T, A, C, G, T] := by decide

example : cross₂ = [G, A, C, G, T] := by decide

example : rep₁ = [A, C, G, A, C] := by decide

example : rep₂ = [A, C, A, C, A] := by decide

/-! ### `trace` -/

example : trace ([] : List (PointEdit Nuc)) 5 = some 5 := by decide

example : trace [insert 0 T, (delete 2 : PointEdit Nuc)] 0 = some 1 := by decide

example : trace [insert 0 T, (delete 2 : PointEdit Nuc)] 1 = none := by decide

example : trace [insert 0 T, (delete 2 : PointEdit Nuc)] 2 = some 2 := by decide

example : trace [insert 0 T, (delete 2 : PointEdit Nuc)] 2 ≠ some 3 := by decide

/-! ### `kmerSet` -/

example : kmerSet 2 [A, C, A] = {[A, C], [C, A]} := by decide

example : [A, A] ∉ kmerSet 2 [A, C, A] := by decide

example : kmerSet 4 [A, C, A] = ∅ := by decide

example : kmerSet 2 pos₁ ∩ kmerSet 2 pos₂ = {[A, C], [C, G]} := by decide

example : (kmerSet 2 pos₁ ∪ kmerSet 2 pos₂).card = 5 := by decide

/-! ### `orderedKmerMatch` -/

example : orderedKmerMatch 2 pos₁ pos₂ = 2 := by decide

-- Crossing shared `2`-mers: two of the three can be matched colinearly.
example : orderedKmerMatch 2 pos₁ cross₂ = 2 := by decide

example : (kmerSet 2 pos₁ ∩ kmerSet 2 cross₂).card = 3 := by decide

-- A repeated `2`-mer: two colinear matches of the single shared `2`-mer.
example : orderedKmerMatch 2 rep₁ rep₂ = 2 := by decide

example : (kmerSet 2 rep₁ ∩ kmerSet 2 rep₂).card = 1 := by decide

/-! ### `orderedKmerJaccard` -/

theorem orderedKmerJaccard_pos : orderedKmerJaccard 2 pos₁ pos₂ = 2 / 5 := by
  rw [orderedKmerJaccard, show orderedKmerMatch 2 pos₁ pos₂ = 2 by decide,
    show (kmerSet 2 pos₁ ∪ kmerSet 2 pos₂).card = 5 by decide]
  norm_num

theorem orderedKmerJaccard_cross : orderedKmerJaccard 2 pos₁ cross₂ = 1 / 2 := by
  rw [orderedKmerJaccard, show orderedKmerMatch 2 pos₁ cross₂ = 2 by decide,
    show (kmerSet 2 pos₁ ∪ kmerSet 2 cross₂).card = 4 by decide]
  norm_num

theorem jaccardIndex_cross : jaccardIndex (kmerSet 2 pos₁) (kmerSet 2 cross₂) = 3 / 4 := by
  rw [jaccardIndex, show (kmerSet 2 pos₁ ∩ kmerSet 2 cross₂).card = 3 by decide,
    show (kmerSet 2 pos₁ ∪ kmerSet 2 cross₂).card = 4 by decide]
  norm_num

theorem orderedKmerJaccard_rep : orderedKmerJaccard 2 rep₁ rep₂ = 1 / 2 := by
  rw [orderedKmerJaccard, show orderedKmerMatch 2 rep₁ rep₂ = 2 by decide,
    show (kmerSet 2 rep₁ ∪ kmerSet 2 rep₂).card = 4 by decide]
  norm_num

theorem jaccardIndex_rep : jaccardIndex (kmerSet 2 rep₁) (kmerSet 2 rep₂) = 1 / 4 := by
  rw [jaccardIndex, show (kmerSet 2 rep₁ ∩ kmerSet 2 rep₂).card = 1 by decide,
    show (kmerSet 2 rep₁ ∪ kmerSet 2 rep₂).card = 4 by decide]
  norm_num

example : orderedKmerJaccard 2 pos₁ cross₂ ≠ jaccardIndex (kmerSet 2 pos₁) (kmerSet 2 cross₂) := by
  rw [orderedKmerJaccard_cross, jaccardIndex_cross]
  norm_num

example : orderedKmerJaccard 2 ([] : List Nuc) [] = 0 := by
  simp [orderedKmerJaccard, kmerSet, kmers]

/-! ### `SharedKmersUnmutated` -/

theorem shared_pos : SharedKmersUnmutated 2 anc [substitute 3 A] [insert 0 T] := by
  intro w hw
  rw [show kmerSet 2 pos₁ ∩ kmerSet 2 pos₂ = {[A, C], [C, G]} by decide,
    Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl
  · exact ⟨0, 1, 0, by decide, by decide, by decide, by decide⟩
  · exact ⟨1, 2, 1, by decide, by decide, by decide, by decide⟩

-- The shared `2`-mer `GA` of `ACGA` and `GACGT` occurs nowhere in the ancestor `ACGT`.
theorem not_shared_cross : ¬ SharedKmersUnmutated 2 anc [substitute 3 A] [insert 0 G] := by
  intro h
  obtain ⟨_, _, _, -, -, hp, -⟩ := h [G, A] (by decide)
  have hmem := List.mem_of_getElem? hp
  revert hmem
  decide

-- The repeated shared `2`-mer `AC` is an unmutated ancestral copy at position `0` of both.
theorem shared_rep :
    SharedKmersUnmutated 2 rep₀ [substitute 3 A, substitute 4 C]
      [substitute 2 A, substitute 3 C] := by
  intro w hw
  rw [show kmerSet 2 rep₁ ∩ kmerSet 2 rep₂ = {[A, C]} by decide, Finset.mem_singleton] at hw
  subst hw
  exact ⟨0, 0, 0, by decide, by decide, by decide, by decide⟩

-- Deleting the `C` of `AC` and inserting a new `C` gives `AC` again, but its second letter no
-- longer descends from the ancestor, so the shared `2`-mer `AC` is not an unmutated copy.
theorem not_shared_reinserted : ¬ SharedKmersUnmutated 2 [A, C] [] [delete 1, insert 1 C] := by
  intro h
  obtain ⟨_, j, p, -, -, hp, htr⟩ := h [A, C] (by decide)
  obtain ⟨hp', -⟩ := List.getElem?_eq_some_iff.1 hp
  have hp0 : p = 0 := by simp [kmers] at hp'; omega
  subst hp0
  have := (htr 1 (by decide)).2
  simp [trace, PointEdit.track] at this

example : applyAll [delete 1, insert 1 C] [A, C] = [A, C] := by decide

/-! ### The main results on the examples -/

example : orderedKmerJaccard 2 pos₁ pos₂ = jaccardIndex (kmerSet 2 pos₁) (kmerSet 2 pos₂) :=
  orderedKmerJaccard_eq_jaccardIndex (by decide) (by decide) shared_pos

example : jaccardIndex (kmerSet 2 pos₁) (kmerSet 2 pos₂) = 2 / 5 := by
  rw [← orderedKmerJaccard_eq_jaccardIndex (by decide) (by decide) shared_pos,
    orderedKmerJaccard_pos]

example : IsColinear (matchPairs (kmers 2 pos₁) (kmers 2 pos₂)) :=
  isColinear_matchPairs_kmers (by decide) (by decide) shared_pos

example : ¬ IsColinear (matchPairs (kmers 2 pos₁) (kmers 2 cross₂)) := by decide

example : scan (kmers 2 pos₁) (kmers 2 pos₂) = orderedKmerMatch 2 pos₁ pos₂ :=
  (scan_kmers_eq_orderedKmerMatch (by decide) (by decide) shared_pos).1

example : scan (kmers 2 pos₁) (kmers 2 pos₂) = 2 := by
  rw [show kmers 2 pos₁ = [[A, C], [C, G], [G, A]] by decide,
    show kmers 2 pos₂ = [[T, A], [A, C], [C, G], [G, T]] by decide]
  simp [scan]

-- Without the no-repeat hypothesis the indices differ, although every shared `2`-mer is an
-- unmutated ancestral copy.
example : ¬ (kmers 2 rep₁).Nodup := by decide

example : orderedKmerJaccard 2 rep₁ rep₂ ≠ jaccardIndex (kmerSet 2 rep₁) (kmerSet 2 rep₂) := by
  rw [orderedKmerJaccard_rep, jaccardIndex_rep]
  norm_num

-- A parallel substitution creates the shared `2`-mer `AG` in both copies at descendants of
-- position `0`, but the ancestral `2`-mer there is `AC`.
theorem not_shared_parallel_substitution :
    ¬ SharedKmersUnmutated 2 [A, C] [substitute 1 G] [substitute 1 G] := by
  intro h
  obtain ⟨_, _, _, -, -, hp, -⟩ := h [A, G] (by decide)
  have hmem := List.mem_of_getElem? hp
  revert hmem
  decide

-- The reinsertion example with the two histories swapped: now the first copy breaks the trace.
theorem not_shared_reinserted_first :
    ¬ SharedKmersUnmutated 2 [A, C] [delete 1, insert 1 C] [] := by
  intro h
  obtain ⟨_, _, p, -, -, hp, htr⟩ := h [A, C] (by decide)
  obtain ⟨hp1, -⟩ := List.getElem?_eq_some_iff.1 hp
  have hp0 : p = 0 := by simp [kmers] at hp1; omega
  subst hp0
  have := (htr 1 (by decide)).1
  simp [trace, PointEdit.track] at this

-- The ancestral `AC` traces to position `0` of the copy `GCAC`, whose `2`-mer there is `GC`;
-- the `AC` of `GCAC` at position `2` descends from no ancestral position.
theorem not_shared_substituted_first :
    ¬ SharedKmersUnmutated 2 [A, C] [substitute 0 G, insert 2 A, insert 3 C] [] := by
  intro h
  obtain ⟨i, _, p, hi, -, hp, htr⟩ := h [A, C] (by decide)
  obtain ⟨hp1, -⟩ := List.getElem?_eq_some_iff.1 hp
  have hp0 : p = 0 := by simp [kmers] at hp1; omega
  subst hp0
  have h0 := (htr 0 (by decide)).1
  have hi0 : i = 0 := by simp [trace, PointEdit.track] at h0; omega
  subst hi0
  revert hi
  decide

-- The same example with the two histories swapped.
theorem not_shared_substituted_second :
    ¬ SharedKmersUnmutated 2 [A, C] [] [substitute 0 G, insert 2 A, insert 3 C] := by
  intro h
  obtain ⟨_, j, p, -, hj, hp, htr⟩ := h [A, C] (by decide)
  obtain ⟨hp1, -⟩ := List.getElem?_eq_some_iff.1 hp
  have hp0 : p = 0 := by simp [kmers] at hp1; omega
  subst hp0
  have h0 := (htr 0 (by decide)).2
  have hj0 : j = 0 := by simp [trace, PointEdit.track] at h0; omega
  subst hj0
  revert hj
  decide

end DomainsTest.Biology.ComputationalBiology.ParalogKmerJaccard
