/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ComputerScience.PreferredPaths

/-!
# Tests for preferred paths

The examples derive uniqueness from shared keys, specialize the length bound for seven and
six keys, and check occupied and absent depths in a perfect reference tree. They also check
left and right selections, an access to a node itself, untouched subtrees, leaves and
a node with only a left child on `MathlibExtTest.ComputerScience.PreferredPaths.seven` and
`MathlibExtTest.ComputerScience.PreferredPaths.six`.

The concrete reference-tree witnesses are
`MathlibExtTest.ComputerScience.PreferredPaths.seven_reference` and
`MathlibExtTest.ComputerScience.PreferredPaths.six_reference`. They use
`MathlibExtTest.ComputerScience.PreferredPaths.breadth_first_suffix`,
`MathlibExtTest.ComputerScience.PreferredPaths.seven_lookup`,
`MathlibExtTest.ComputerScience.PreferredPaths.seven_complete`,
`MathlibExtTest.ComputerScience.PreferredPaths.six_lookup` and
`MathlibExtTest.ComputerScience.PreferredPaths.six_complete` to check completeness,
unique keys and strict ordering.

`MathlibExtTest.ComputerScience.PreferredPaths.seven_subtree_left` and
`MathlibExtTest.ComputerScience.PreferredPaths.seven_subtree_root` establish subtree
membership for `MathlibExtTest.ComputerScience.PreferredPaths.seven_zero_path`,
the three-node preferred path containing key zero after `[0, 6, 3]`.
The examples check its uniqueness and that its length attains the bound.

The exclusions used in the concrete checks are
`MathlibExtTest.ComputerScience.PreferredPaths.six_not_left` and
`MathlibExtTest.ComputerScience.PreferredPaths.seven_not_left`.

## Main results

* `MathlibExtTest.ComputerScience.PreferredPaths.shared_key_paths_eq`: preferred paths in a
  seven-key complete reference tree after the history `[0, 6, 3]` that both contain an address
  holding the same key are equal.

Source: Erik D. Demaine, Dion Harmon, John Iacono and Mihai Pătraşcu,
*Dynamic Optimality—Almost*, SIAM Journal on Computing 37(1) (2007); FOCS (2004).
-/

set_option autoImplicit false

namespace MathlibExtTest.ComputerScience.PreferredPaths

open Cslib.Algorithms.Lean.BinarySearchTree.PreferredPaths

private def seven : BinaryTree (Fin 7) :=
  .node 3 (.node 1 (.node 0 .nil .nil) (.node 2 .nil .nil))
    (.node 5 (.node 4 .nil .nil) (.node 6 .nil .nil))

private def six : BinaryTree (Fin 6) :=
  .node 3 (.node 1 (.node 0 .nil .nil) (.node 2 .nil .nil))
    (.node 5 (.node 4 .nil .nil) .nil)

private theorem breadth_first_suffix (suffix : List Bool) (start : ℕ) :
    start ≤ suffix.foldl (fun i right => 2 * i + if right then 1 else 0) start := by
  induction suffix generalizing start with
  | nil => simp
  | cons b suffix ih =>
    have h := ih (2 * start + if b then 1 else 0)
    cases b <;> simp only [List.foldl_cons, Bool.false_eq_true, ↓reduceIte] at * <;> omega

private theorem seven_lookup (address : List Bool) (key : Fin 7) :
    seven.get (addressIndex address) = some key ↔
      (address = [] ∧ 3 = key) ∨
      (address = [false] ∧ 1 = key) ∨
      (address = [true] ∧ 5 = key) ∨
      (address = [false, false] ∧ 0 = key) ∨
      (address = [false, true] ∧ 2 = key) ∨
      (address = [true, false] ∧ 4 = key) ∨
      (address = [true, true] ∧ 6 = key) := by
  cases address with
  | nil => simp [seven, addressIndex, BinaryTree.get]
  | cons a address =>
    cases address with
    | nil => cases a <;> simp [seven, addressIndex, BinaryTree.get]
    | cons b address =>
      cases address with
      | nil => cases a <;> cases b <;> simp [seven, addressIndex, BinaryTree.get]
      | cons c address =>
        cases a <;> cases b <;> cases c <;> simp [seven, addressIndex, BinaryTree.get]

private theorem seven_complete (address : List Bool) :
    (seven.get (addressIndex address)).isSome ↔ heapIndex address ≤ 7 := by
  cases address with
  | nil => decide
  | cons a address =>
    cases address with
    | nil => cases a <;> decide
    | cons b address =>
      cases address with
      | nil => cases a <;> cases b <;> decide
      | cons c address =>
        have h := breadth_first_suffix address
          (2 * (2 * (2 * 1 + if a then 1 else 0) + if b then 1 else 0) +
            if c then 1 else 0)
        cases a <;> cases b <;> cases c <;>
          simp [seven, addressIndex, BinaryTree.get, heapIndex] <;>
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd, Nat.reduceMul] at h <;> omega

private theorem seven_reference : IsReferenceTree seven := by
  refine ⟨seven_complete, ?_, ?_⟩
  · intro key
    have hk : key = 0 ∨ key = 1 ∨ key = 2 ∨ key = 3 ∨ key = 4 ∨ key = 5 ∨ key = 6 := by
      have h := key.isLt
      rcases key with ⟨key, hkey⟩
      omega
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [seven_lookup] <;> simp
  · intro address key h
    rcases (seven_lookup address key).1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      constructor <;> intro x hx <;>
      rcases hx with ⟨suffix, hs⟩ <;>
      simp only [List.nil_append, List.cons_append, seven_lookup, List.cons.injEq] at hs <;>
      rcases hs with ⟨ha, rfl⟩ | ⟨ha, rfl⟩ | ⟨ha, rfl⟩ | ⟨ha, rfl⟩ |
        ⟨ha, rfl⟩ | ⟨ha, rfl⟩ | ⟨ha, rfl⟩ <;>
      simp only [List.cons_ne_nil, Bool.false_eq_true,
        Bool.true_eq_false, and_false, false_and, true_and] at ha <;> decide

private theorem six_lookup (address : List Bool) (key : Fin 6) :
    six.get (addressIndex address) = some key ↔
      (address = [] ∧ 3 = key) ∨
      (address = [false] ∧ 1 = key) ∨
      (address = [true] ∧ 5 = key) ∨
      (address = [false, false] ∧ 0 = key) ∨
      (address = [false, true] ∧ 2 = key) ∨
      (address = [true, false] ∧ 4 = key) := by
  cases address with
  | nil => simp [six, addressIndex, BinaryTree.get]
  | cons a address =>
    cases address with
    | nil => cases a <;> simp [six, addressIndex, BinaryTree.get]
    | cons b address =>
      cases address with
      | nil => cases a <;> cases b <;> simp [six, addressIndex, BinaryTree.get]
      | cons c address =>
        cases a <;> cases b <;> cases c <;> simp [six, addressIndex, BinaryTree.get]

private theorem six_complete (address : List Bool) :
    (six.get (addressIndex address)).isSome ↔ heapIndex address ≤ 6 := by
  cases address with
  | nil => decide
  | cons a address =>
    cases address with
    | nil => cases a <;> decide
    | cons b address =>
      cases address with
      | nil => cases a <;> cases b <;> decide
      | cons c address =>
        have h := breadth_first_suffix address
          (2 * (2 * (2 * 1 + if a then 1 else 0) + if b then 1 else 0) +
            if c then 1 else 0)
        cases a <;> cases b <;> cases c <;>
          simp [six, addressIndex, BinaryTree.get, heapIndex] <;>
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd, Nat.reduceMul] at h <;> omega

private theorem six_reference : IsReferenceTree six := by
  refine ⟨six_complete, ?_, ?_⟩
  · intro key
    have hk : key = 0 ∨ key = 1 ∨ key = 2 ∨ key = 3 ∨ key = 4 ∨ key = 5 := by
      have h := key.isLt
      rcases key with ⟨key, hkey⟩
      omega
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [six_lookup] <;> simp
  · intro address key h
    rcases (six_lookup address key).1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      constructor <;> intro x hx <;>
      rcases hx with ⟨suffix, hs⟩ <;>
      simp only [List.nil_append, List.cons_append, six_lookup, List.cons.injEq] at hs <;>
      rcases hs with ⟨ha, rfl⟩ | ⟨ha, rfl⟩ | ⟨ha, rfl⟩ |
        ⟨ha, rfl⟩ | ⟨ha, rfl⟩ | ⟨ha, rfl⟩ <;>
      simp only [List.cons_ne_nil, Bool.false_eq_true,
        Bool.true_eq_false, and_false, false_and, true_and] at ha <;> decide

/-- `MathlibExtTest.ComputerScience.PreferredPaths.shared_key_paths_eq` shows that two
preferred paths in a seven-key complete reference tree after the history `[0, 6, 3]`
are equal if both contain an address holding the same key. -/
public theorem shared_key_paths_eq (P : BinaryTree (Fin 7)) (hP : IsReferenceTree P)
    (p q : List (List Bool)) (key : Fin 7)
    (hp : IsPreferredPath P [0, 6, 3] p) (hq : IsPreferredPath P [0, 6, 3] q)
    (hpk : ∃ a ∈ p, P.get (addressIndex a) = some key)
    (hqk : ∃ a ∈ q, P.get (addressIndex a) = some key) : p = q := by
  obtain ⟨path, _, hu⟩ := (preferredPaths_partition_and_length P hP [0, 6, 3, 2] 3).1 key
  exact (hu p ⟨hp, hpk⟩).trans (hu q ⟨hq, hqk⟩).symm

example (p : List (List Bool)) (hp : IsPreferredPath seven [0, 6, 3] p) :
    p.Nodup ∧ p.length < 4 := by
  obtain ⟨hn, hl⟩ :=
    (preferredPaths_partition_and_length seven seven_reference [0, 6, 3, 2] 3).2.1 p hp
  refine ⟨hn, ?_⟩
  have hc : Nat.clog 2 (7 + 1) = 3 := by decide
  omega

example (p : List (List Bool)) (hp : IsPreferredPath six [0, 5, 3] p) :
    p.Nodup ∧ p.length < 4 := by
  obtain ⟨hn, hl⟩ :=
    (preferredPaths_partition_and_length six six_reference [0, 5, 3] 3).2.1 p hp
  refine ⟨hn, ?_⟩
  have hc : Nat.clog 2 (6 + 1) = 3 := by decide
  omega

example :
    (seven.get (addressIndex [false, true])).isSome ∧
      ¬ (seven.get (addressIndex [false, true, false])).isSome := by
  have hdepth :=
    (preferredPaths_partition_and_length seven seven_reference [0, 6, 3] 2).2.2 3 (by decide)
  exact ⟨(hdepth [false, true]).2 (by decide),
    fun h => (by decide : ¬ [false, true, false].length < 3)
      ((hdepth [false, true, false]).1 h)⟩

private theorem seven_subtree_left (key : Fin 7) :
    key ∈ subtreeKeys seven [false] ↔ 1 = key ∨ 0 = key ∨ 2 = key := by
  simp [subtreeKeys, seven_lookup, exists_or]

private theorem seven_subtree_root (key : Fin 7) : key ∈ subtreeKeys seven [] := by
  obtain ⟨address, h, _⟩ := seven_reference.2.1 key
  exact ⟨address, h⟩

private theorem seven_zero_path : IsPreferredPath seven [0, 6, 3]
    [[], [false], [false, false]] := by
  classical
  have hroot : preferredChild seven [0, 6, 3] [] = some [false] := by
    have hl : (3 : Fin 7) ∈ leftRegion seven [] := Or.inl rfl
    have hr : mostRecent seven [0, 6, 3] [] = some 3 := by
      simp [mostRecent, seven_subtree_root]
    simp only [preferredChild, hr, hl]
    simp [seven, addressIndex, BinaryTree.get]
  have hleft : preferredChild seven [0, 6, 3] [false] = some [false, false] := by
    have hl : (0 : Fin 7) ∈ leftRegion seven [false] := Or.inr ⟨[], rfl⟩
    have hr : mostRecent seven [0, 6, 3] [false] = some 0 := by
      simp [mostRecent, seven_subtree_left]
    simp only [preferredChild, hr, hl]
    simp [seven, addressIndex, BinaryTree.get]
  have hend : preferredChild seven [0, 6, 3] [false, false] = none := by
    simp [preferredChild, seven, addressIndex, BinaryTree.get]
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · intro address ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> decide
  · simp [hroot, hleft]
  · intro address ha parent
    have he : address = [] := by simpa using ha.symm
    subst address
    cases hm : mostRecent seven [0, 6, 3] parent <;>
      simp only [preferredChild, hm] <;> split_ifs <;> simp
  · intro address ha
    have he : address = [false, false] := by simpa using ha.symm
    subst address
    exact hend

example : ∃! path : List (List Bool),
    IsPreferredPath seven [0, 6, 3] path ∧
      ∃ address ∈ path, seven.get (addressIndex address) = some 0 := by
  exact (preferredPaths_partition_and_length seven seven_reference [0, 6, 3] 3).1 0

example (path : List (List Bool)) (hp : IsPreferredPath seven [0, 6, 3] path)
    (hk : ∃ address ∈ path, seven.get (addressIndex address) = some 0) :
    path = [[], [false], [false, false]] := by
  exact shared_key_paths_eq seven seven_reference path [[], [false], [false, false]] 0
    hp seven_zero_path hk ⟨[false, false], by simp, rfl⟩

example : [[], [false], [false, false]].length = Nat.clog 2 (7 + 1) ∧
    [[], [false], [false, false]].Nodup := by
  have h := (preferredPaths_partition_and_length seven seven_reference [0, 6, 3] 3).2.1
    [[], [false], [false, false]] seven_zero_path
  exact ⟨by decide, h.1⟩

example : ∃ path : List (List Bool), IsPreferredPath six [0, 5, 3] path ∧
    (∃ address ∈ path, six.get (addressIndex address) = some 4) ∧
      path.Nodup ∧ path.length ≤ 3 := by
  have h := preferredPaths_partition_and_length six six_reference [0, 5, 3] 3
  obtain ⟨path, ⟨hp, hk⟩, _⟩ := h.1 4
  obtain ⟨hn, hl⟩ := h.2.1 path hp
  have hc : Nat.clog 2 (6 + 1) = 3 := by decide
  exact ⟨path, hp, hk, hn, by simpa only [hc] using hl⟩

example : preferredChild seven [3] [] = some [false] := by
  classical
  have hm : (3 : Fin 7) ∈ subtreeKeys seven [] := ⟨[], rfl⟩
  have hl : (3 : Fin 7) ∈ leftRegion seven [] := Or.inl rfl
  have hr : mostRecent seven [3] [] = some 3 := by simp [mostRecent, hm]
  simp only [preferredChild, hr, hl]
  simp [seven, addressIndex, BinaryTree.get]

example : preferredChild seven [0] [] = some [false] := by
  classical
  have hm : (0 : Fin 7) ∈ subtreeKeys seven [] := ⟨[false, false], rfl⟩
  have hl : (0 : Fin 7) ∈ leftRegion seven [] := Or.inr ⟨[false], rfl⟩
  have hr : mostRecent seven [0] [] = some 0 := by simp [mostRecent, hm]
  simp only [preferredChild, hr, hl]
  simp [seven, addressIndex, BinaryTree.get]

private theorem six_not_left : (5 : Fin 6) ∉ leftRegion six [] := by
  rintro (h | ⟨suffix, hs⟩)
  · simp [six, addressIndex, BinaryTree.get] at h
  · cases suffix with
    | nil => simp [six, addressIndex, BinaryTree.get] at hs
    | cons b suffix =>
      cases suffix with
      | nil => cases b <;> simp [six, addressIndex, BinaryTree.get] at hs
      | cons c suffix => cases b <;> cases c <;> simp [six, addressIndex, BinaryTree.get] at hs

private theorem seven_not_left : (6 : Fin 7) ∉ leftRegion seven [] := by
  rintro (h | ⟨suffix, hs⟩)
  · simp [seven, addressIndex, BinaryTree.get] at h
  · cases suffix with
    | nil => simp [seven, addressIndex, BinaryTree.get] at hs
    | cons b suffix =>
      cases suffix with
      | nil => cases b <;> simp [seven, addressIndex, BinaryTree.get] at hs
      | cons c suffix => cases b <;> cases c <;> simp [seven, addressIndex, BinaryTree.get] at hs

example : preferredChild seven [6] [] = some [true] := by
  classical
  have hm : (6 : Fin 7) ∈ subtreeKeys seven [] := ⟨[true, true], rfl⟩
  have hr : mostRecent seven [6] [] = some 6 := by simp [mostRecent, hm]
  simp only [preferredChild, hr, seven_not_left]
  simp [seven, addressIndex, BinaryTree.get]

example : preferredChild seven [6] [false] = none := by
  classical
  have hm : (6 : Fin 7) ∉ subtreeKeys seven [false] := by
    intro h
    exact seven_not_left (Or.inr h)
  have hr : mostRecent seven [6] [false] = none := by simp [mostRecent, hm]
  simp [preferredChild, hr]

example : preferredChild seven [0, 6, 3] [true, true] = none := by
  simp [preferredChild, seven, addressIndex, BinaryTree.get]

example : preferredChild six [5] [true] = some [true, false] := by
  classical
  have hm : (5 : Fin 6) ∈ subtreeKeys six [true] := ⟨[], rfl⟩
  have hl : (5 : Fin 6) ∈ leftRegion six [true] := Or.inl rfl
  have hr : mostRecent six [5] [true] = some 5 := by simp [mostRecent, hm]
  simp only [preferredChild, hr, hl]
  simp [six, addressIndex, BinaryTree.get]

example : preferredChild six [5] [] = some [true] := by
  classical
  have hm : (5 : Fin 6) ∈ subtreeKeys six [] := ⟨[true], rfl⟩
  have hr : mostRecent six [5] [] = some 5 := by simp [mostRecent, hm]
  simp only [preferredChild, hr, six_not_left]
  simp [six, addressIndex, BinaryTree.get]

end MathlibExtTest.ComputerScience.PreferredPaths
