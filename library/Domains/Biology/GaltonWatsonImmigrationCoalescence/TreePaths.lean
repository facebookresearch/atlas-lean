/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.TakeDrop

/-!
# Finite path-addressed branching trees

For any assignment of a natural number of children to each finite path, `treePaths T n`
consists of the addresses at depth `n`. Generation `n + 1` is obtained by appending one child
index to each depth-`n` address, and its size is the sum of the depth-`n` sizes of the root's
child subtrees.
-/

@[expose] public section

namespace WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted

open Finset

/-- Generation `m` of a single tree whose offspring counts are indexed by relative paths. -/
def treePaths (T : List ℕ → ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | m + 1 => (range (T [])).biUnion fun i => (treePaths (fun q => T (i :: q)) m).image (i :: ·)

/-- The generation size of one tree at depth `m`. -/
def treeSize (T : List ℕ → ℕ) (m : ℕ) := (treePaths T m).card

/-- Branching at the root splits the generation among its children. -/
public theorem treeSize_succ (T : List ℕ → ℕ) (m : ℕ) :
    treeSize T (m + 1) = ∑ i ∈ range (T []), treeSize (fun q => T (i :: q)) m := by
  unfold treeSize
  rw [treePaths, card_biUnion]
  · exact sum_congr rfl fun i _ => card_image_of_injective _ (fun _ _ he => (List.cons.inj he).2)
  · intro i _ j _ hij
    apply disjoint_left.mpr
    rintro _ ha hb
    obtain ⟨q, _, rfl⟩ := mem_image.mp ha
    obtain ⟨r, _, he⟩ := mem_image.mp hb
    exact hij (List.cons.inj he).1.symm

/-- Every path at depth `n` has length `n`. -/
theorem path_len {T : List ℕ → ℕ} {n : ℕ} {q : List ℕ} (h : q ∈ treePaths T n) :
    q.length = n := by
  induction n generalizing T q with
  | zero => simpa [treePaths] using congrArg List.length (mem_singleton.mp h)
  | succ n ih =>
    obtain ⟨i, _, hq⟩ := mem_biUnion.mp h
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hq
    simp [ih hr]

private theorem cons_mem {T : List ℕ → ℕ} {n i : ℕ} {q : List ℕ} :
    i :: q ∈ treePaths T (n + 1) ↔ i < T [] ∧ q ∈ treePaths (fun r => T (i :: r)) n := by
  rw [treePaths]
  constructor
  · intro h
    obtain ⟨j, hj, he⟩ := mem_biUnion.mp h
    obtain ⟨r, hr, hqr⟩ := mem_image.mp he
    obtain ⟨rfl, rfl⟩ := List.cons.inj hqr
    exact ⟨mem_range.mp hj, hr⟩
  · rintro ⟨hi, hq⟩
    exact mem_biUnion.mpr ⟨i, mem_range.mpr hi, mem_image_of_mem _ hq⟩

private theorem path_append_iff {T : List ℕ → ℕ} {n : ℕ} {q : List ℕ} {j : ℕ} :
    q ++ [j] ∈ treePaths T (n + 1) ↔ q ∈ treePaths T n ∧ j < T q := by
  induction n generalizing q T with
  | zero =>
    cases q with
    | nil => simp [treePaths]
    | cons i q => simp [treePaths, List.append_eq_nil_iff]
  | succ n ih =>
    cases q with
    | nil =>
      simp [treePaths]
    | cons i q =>
      simp only [List.cons_append, cons_mem, ih, and_assoc]


/-- Expand a generation at its tips by appending a child index. -/
theorem paths_step (T : List ℕ → ℕ) (n : ℕ) : treePaths T (n + 1) =
    (treePaths T n).biUnion (fun q => (range (T q)).image fun j => q ++ [j]) := by
  ext r
  induction r using List.reverseRecOn with
  | nil => simp [treePaths]
  | append_singleton q j _ =>
    simp only [mem_biUnion, mem_image, mem_range, path_append_iff]
    constructor
    · rintro ⟨hq, hj⟩; exact ⟨q, hq, j, hj, rfl⟩
    · rintro ⟨q', hq, j', hj, he⟩
      have hh := congrArg List.reverse he
      have ht : j' = j ∧ q' = q := by simpa using hh
      obtain ⟨rfl, rfl⟩ := ht
      exact ⟨hq, hj⟩

end WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted
