/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.WalkCoverSafeSequences
import Mathlib.Tactic.FinCases

/-!
# Tests for safe sequences of walk covers via dominators

The examples use two digraphs on `Fin 4`. The `s`-`t` graph `loopGraph` has arcs `0 → 1`,
`1 → 2`, `2 → 1` and `1 → 3`, with source `0` and sink `3`; the vertex `1` occurs twice in the
extension of `2`. The digraph `strandGraph` has arcs `0 → 1`, `0 → 2`, `2 → 3` and `3 → 2`: its
only source is `0` and its only sink is `1`, but `2` does not reach `1`, so it is no `s`-`t`
graph and the vertex set `{2}` has no walk cover.
-/

@[expose] public section

open Digraph
open scoped List

namespace MathlibExtTest.Combinatorics.Digraph.WalkCoverSafeSequences

/-- The arcs `0 → 1`, `1 → 2`, `2 → 1` and `1 → 3` on `Fin 4`. -/
def loopAdj (x y : Fin 4) : Prop :=
  (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) ∨ (x = 1 ∧ y = 3)

/-- The `s`-`t` graph with arcs `0 → 1`, `1 → 2`, `2 → 1` and `1 → 3`. -/
def loopGraph : Digraph (Fin 4) := ⟨loopAdj⟩

instance : DecidableRel loopGraph.Adj := fun x y =>
  inferInstanceAs (Decidable ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) ∨
    (x = 1 ∧ y = 3)))

/-- The arcs `0 → 1`, `0 → 2`, `2 → 3` and `3 → 2` on `Fin 4`. -/
def strandAdj (x y : Fin 4) : Prop :=
  (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2)

/-- The digraph with arcs `0 → 1`, `0 → 2`, `2 → 3` and `3 → 2`. -/
def strandGraph : Digraph (Fin 4) := ⟨strandAdj⟩

instance : DecidableRel strandGraph.Adj := fun x y =>
  inferInstanceAs (Decidable ((x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 3) ∨
    (x = 3 ∧ y = 2)))

/-! ### Helper facts about walks -/

section Helpers

variable {V : Type*} {H : Digraph V}

theorem walk_head_mem {u v : V} {w : List V} (h : H.IsWalkBetween u v w) : u ∈ w := by
  obtain ⟨ys, rfl⟩ := List.head?_eq_some_iff.1 h.2.1
  simp

theorem walk_last_mem {u v : V} {w : List V} (h : H.IsWalkBetween u v w) : v ∈ w := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 h.2.2
  simp

/-- A vertex whose only in-neighbour is `x` is `s`-dominated by `x`, unless it is `s`. -/
theorem sDominates_of_unique_pred {s v x : V} (hv : v ≠ s) (hx : ∀ y, H.Adj y v → y = x) :
    H.SDominates s x v := by
  intro p hp
  obtain ⟨p', rfl⟩ := List.getLast?_eq_some_iff.1 hp.1.2.2
  have hne : p' ≠ [] := by
    rintro rfl
    exact hv (by simpa using hp.1.2.1)
  have hadj := hp.1.1.rel_getLast_head_of_append hne (List.cons_ne_nil v [])
  simp only [List.head_cons] at hadj
  rw [← hx _ hadj]
  exact List.mem_append_left _ (List.getLast_mem hne)

/-- A vertex whose only out-neighbour is `x` is `t`-dominated by `x`, unless it is `t`. -/
theorem tDominates_of_unique_succ {t v x : V} (hv : v ≠ t) (hx : ∀ y, H.Adj v y → y = x) :
    H.TDominates t x v := by
  intro p hp
  obtain ⟨p', rfl⟩ := List.head?_eq_some_iff.1 hp.1.2.1
  cases p' with
  | nil => exact absurd (by simpa using hp.1.2.2) hv
  | cons y p' =>
    rw [← hx y (List.isChain_cons_cons.1 hp.1.1).1]
    simp

theorem sDominates_source (s v : V) : H.SDominates s s v := fun _ hp => walk_head_mem hp.1

theorem sDominates_refl (s v : V) : H.SDominates s v v := fun _ hp => walk_last_mem hp.1

theorem tDominates_sink (t v : V) : H.TDominates t t v := fun _ hp => walk_last_mem hp.1

theorem tDominates_refl (t v : V) : H.TDominates t v v := fun _ hp => walk_head_mem hp.1

/-- Walks that start in an arc-closed set stay in it. -/
theorem last_mem_of_closed {S : Set V} (hS : ∀ x y, x ∈ S → H.Adj x y → y ∈ S) :
    ∀ (w : List V) (u v : V), H.IsWalkBetween u v w → u ∈ S → v ∈ S := by
  intro w
  induction w with
  | nil => intro u v h; simp [IsWalkBetween] at h
  | cons a l ih =>
    intro u v h hu
    obtain ⟨c, hh, hl⟩ := h
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases l with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      exact hl ▸ hu
    | cons b l =>
      exact ih b v ⟨(List.isChain_cons_cons.1 c).2, rfl, by simpa using hl⟩
        (hS a b hu (List.isChain_cons_cons.1 c).1)

/-- The part of a walk after one of its entries is a walk. -/
theorem walk_suffix {u v x : V} {l r : List V} (h : H.IsWalkBetween u v (l ++ x :: r)) :
    H.IsWalkBetween x v (x :: r) :=
  ⟨h.1.suffix (List.suffix_append l _), rfl, by simpa [List.getLast?_append] using h.2.2⟩

end Helpers

/-! ### Walks, paths and reachability -/

/-- A walk revisiting `1` (positive instance of `IsWalkBetween`). -/
example : loopGraph.IsWalkBetween 0 3 [0, 1, 2, 1, 3] := ⟨by decide, rfl, rfl⟩

/-- `[0, 3]` skips the missing arc `0 → 3` (negative instance). -/
example : ¬ loopGraph.IsWalkBetween 0 3 [0, 3] := fun h => absurd h.1 (by decide)

/-- The empty list is no walk (negative instance). -/
example : ¬ loopGraph.IsWalkBetween 0 0 [] := by simp [IsWalkBetween]

/-- The length-zero walk `[2]` (positive instance). -/
example : loopGraph.IsWalkBetween 2 2 [2] := ⟨by decide, rfl, rfl⟩

/-- A path (positive instance of `IsPathBetween`). -/
example : loopGraph.IsPathBetween 0 3 [0, 1, 3] := ⟨⟨by decide, rfl, rfl⟩, by decide⟩

/-- A walk that repeats `1` is no path (negative instance). -/
example : ¬ loopGraph.IsPathBetween 0 3 [0, 1, 2, 1, 3] := fun h => absurd h.2 (by decide)

/-- `0` reaches `2` through the walk `[0, 1, 2]` (positive instance of
`reflTransGen_iff_exists_isWalkBetween`). -/
example : Relation.ReflTransGen loopGraph.Adj 0 2 :=
  reflTransGen_iff_exists_isWalkBetween.2 ⟨[0, 1, 2], by decide, rfl, rfl⟩

/-- The sink `3` reaches only itself, so not `0` (negative instance). -/
theorem not_reaches_three_zero : ¬ Relation.ReflTransGen loopGraph.Adj 3 0 := by
  intro h
  obtain ⟨w, hw⟩ := reflTransGen_iff_exists_isWalkBetween.1 h
  have := last_mem_of_closed (H := loopGraph) (S := {3})
    (fun x y hx hxy => by
      simp only [Set.mem_singleton_iff] at hx
      subst hx
      exact absurd hxy ((by decide : ∀ z, ¬ loopGraph.Adj 3 z) y))
    w 3 0 hw rfl
  exact absurd this (by decide)

/-! ### `s`-`t` graphs -/

/-- `loopGraph` is an `s`-`t` graph with source `0` and sink `3` (positive instance). -/
theorem loopGraph_isSTGraph : loopGraph.IsSTGraph 0 3 where
  source := by decide
  source_unique := by decide
  sink := by decide
  sink_unique := by decide
  reaches_from_source v := by
    refine reflTransGen_iff_exists_isWalkBetween.2 ?_
    fin_cases v
    · exact ⟨[0], by decide, rfl, rfl⟩
    · exact ⟨[0, 1], by decide, rfl, rfl⟩
    · exact ⟨[0, 1, 2], by decide, rfl, rfl⟩
    · exact ⟨[0, 1, 3], by decide, rfl, rfl⟩
  reaches_to_sink v := by
    refine reflTransGen_iff_exists_isWalkBetween.2 ?_
    fin_cases v
    · exact ⟨[0, 1, 3], by decide, rfl, rfl⟩
    · exact ⟨[1, 3], by decide, rfl, rfl⟩
    · exact ⟨[2, 1, 3], by decide, rfl, rfl⟩
    · exact ⟨[3], by decide, rfl, rfl⟩

/-- In `strandGraph` the vertex `2` does not reach `1`. -/
theorem strand_not_reaches : ¬ Relation.ReflTransGen strandGraph.Adj 2 1 := by
  intro h
  obtain ⟨w, hw⟩ := reflTransGen_iff_exists_isWalkBetween.1 h
  have := last_mem_of_closed (H := strandGraph) (S := {2, 3})
    (fun x y hx hxy => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx with rfl | rfl
      · exact (by decide : ∀ z, strandGraph.Adj 2 z → z = 2 ∨ z = 3) y hxy
      · exact (by decide : ∀ z, strandGraph.Adj 3 z → z = 2 ∨ z = 3) y hxy)
    w 2 1 hw (by simp)
  exact absurd this (by decide)

/-- `strandGraph` has the unique source `0` and the unique sink `1`, but it is no `s`-`t` graph
(negative instance of `IsSTGraph`). -/
example : (∀ x, ¬ strandGraph.Adj x 0) ∧ (∀ v, (∀ x, ¬ strandGraph.Adj x v) → v = 0) ∧
    (∀ x, ¬ strandGraph.Adj 1 x) ∧ (∀ v, (∀ x, ¬ strandGraph.Adj v x) → v = 1) ∧
    ¬ strandGraph.IsSTGraph 0 1 :=
  ⟨by decide, by decide, by decide, by decide, fun h => strand_not_reaches (h.reaches_to_sink 2)⟩

/-! ### Domination -/

/-- `1` `s`-dominates `2`, whose only in-neighbour is `1` (positive instance). -/
theorem sDom_one_two : loopGraph.SDominates 0 1 2 :=
  sDominates_of_unique_pred (by decide) (by decide)

/-- The path `0 → 1 → 3` avoids `2` (negative instance of `SDominates`). -/
example : ¬ loopGraph.SDominates 0 2 3 := fun h =>
  absurd (h [0, 1, 3] ⟨⟨by decide, rfl, rfl⟩, by decide⟩) (by decide)

/-- `1` `t`-dominates `2`, whose only out-neighbour is `1` (positive instance). -/
theorem tDom_one_two : loopGraph.TDominates 3 1 2 :=
  tDominates_of_unique_succ (by decide) (by decide)

/-- `1` `t`-dominates `0`, whose only out-neighbour is `1`. -/
theorem tDom_one_zero : loopGraph.TDominates 3 1 0 :=
  tDominates_of_unique_succ (by decide) (by decide)

/-- The path `0 → 1 → 3` avoids `2` (negative instance of `TDominates`). -/
theorem not_tDom_two_zero : ¬ loopGraph.TDominates 3 2 0 := fun h =>
  absurd (h [0, 1, 3] ⟨⟨by decide, rfl, rfl⟩, by decide⟩) (by decide)

/-! ### Immediate dominators and dominator tree paths -/

theorem immS_zero_one : loopGraph.IsImmSDominator 0 0 1 := by
  refine ⟨by decide, sDominates_source 0 1, fun w hw hdom => ?_⟩
  have hmem := hdom [0, 1] ⟨⟨by decide, rfl, rfl⟩, by decide⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact sDominates_refl 0 0
  · exact absurd rfl hw

theorem immS_one_two : loopGraph.IsImmSDominator 0 1 2 := by
  refine ⟨by decide, sDom_one_two, fun w hw hdom => ?_⟩
  have hmem := hdom [0, 1, 2] ⟨⟨by decide, rfl, rfl⟩, by decide⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact sDominates_source 0 1
  · exact sDominates_refl 0 1
  · exact absurd rfl hw

/-- `0` is no immediate `s`-dominator of `2`: `1` lies between them (negative instance). -/
theorem not_immS_zero_two : ¬ loopGraph.IsImmSDominator 0 0 2 := by
  rintro ⟨-, -, h⟩
  have := h 1 (by decide) sDom_one_two [0] ⟨⟨by decide, rfl, rfl⟩, by decide⟩
  exact absurd this (by decide)

theorem immT_one_two : loopGraph.IsImmTDominator 3 1 2 := by
  refine ⟨by decide, tDom_one_two, fun w hw hdom => ?_⟩
  have hmem := hdom [2, 1, 3] ⟨⟨by decide, rfl, rfl⟩, by decide⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact absurd rfl hw
  · exact tDominates_refl 3 1
  · exact tDominates_sink 3 1

theorem immT_three_one : loopGraph.IsImmTDominator 3 3 1 := by
  refine ⟨by decide, tDominates_sink 3 1, fun w hw hdom => ?_⟩
  have hmem := hdom [1, 3] ⟨⟨by decide, rfl, rfl⟩, by decide⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact absurd rfl hw
  · exact tDominates_refl 3 3

theorem immT_one_zero : loopGraph.IsImmTDominator 3 1 0 := by
  refine ⟨by decide, tDom_one_zero, fun w hw hdom => ?_⟩
  have hmem := hdom [0, 1, 3] ⟨⟨by decide, rfl, rfl⟩, by decide⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact absurd rfl hw
  · exact tDominates_refl 3 1
  · exact tDominates_sink 3 1

/-- `3` is no immediate `t`-dominator of `2`: `1` lies between them (negative instance). -/
example : ¬ loopGraph.IsImmTDominator 3 3 2 := by
  rintro ⟨-, -, h⟩
  have := h 1 (by decide) tDom_one_two [3] ⟨⟨by decide, rfl, rfl⟩, by decide⟩
  exact absurd this (by decide)

/-- The `s`-dominator tree path from `0` to `2` (positive instance of `IsSDomTreePath`). -/
theorem sTree_two : loopGraph.IsSDomTreePath 0 2 [0, 1, 2] :=
  ⟨rfl, rfl, List.isChain_cons_cons.2 ⟨immS_zero_one, List.isChain_pair.2 immS_one_two⟩⟩

/-- `[0, 2]` skips `1` (negative instance of `IsSDomTreePath`). -/
example : ¬ loopGraph.IsSDomTreePath 0 2 [0, 2] := fun h =>
  not_immS_zero_two (List.isChain_pair.1 h.2.2)

/-- The `t`-dominator tree path from `2` to `3` (positive instance of `IsTDomTreePath`). -/
theorem tTree_two : loopGraph.IsTDomTreePath 3 2 [2, 1, 3] :=
  ⟨rfl, rfl, List.isChain_cons_cons.2 ⟨immT_one_two, List.isChain_pair.2 immT_three_one⟩⟩

/-- `[2, 3]` skips `1` (negative instance of `IsTDomTreePath`). -/
example : ¬ loopGraph.IsTDomTreePath 3 2 [2, 3] := fun h => by
  obtain ⟨-, -, h⟩ := List.isChain_pair.1 h.2.2
  have := h 1 (by decide) tDom_one_two [3] ⟨⟨by decide, rfl, rfl⟩, by decide⟩
  exact absurd this (by decide)

/-! ### Tree paths, extensions and the characterization -/

theorem sDomTreePath_two : loopGraph.sDomTreePath 0 2 = [0, 1, 2] :=
  ((loopGraph_isSTGraph.isSDomTreePath_iff 2 _).1 sTree_two).symm

theorem tDomTreePath_two : loopGraph.tDomTreePath 3 2 = [2, 1, 3] :=
  ((loopGraph_isSTGraph.isTDomTreePath_iff 2 _).1 tTree_two).symm

/-- A vertex can occur twice in an extension: `1` occurs in both tree paths of `2`. -/
theorem extension_two : loopGraph.extension 0 3 2 = [0, 1, 2, 1, 3] := by
  rw [extension, sDomTreePath_two, tDomTreePath_two]
  rfl

/-- The `s`-dominator tree path of `2` is not `[0, 2]` (negative instance). -/
example : loopGraph.sDomTreePath 0 2 ≠ [0, 2] := by
  rw [sDomTreePath_two]
  decide

/-- The `t`-dominator tree path of `2` is not `[2, 3]` (negative instance). -/
example : loopGraph.tDomTreePath 3 2 ≠ [2, 3] := by
  rw [tDomTreePath_two]
  decide

/-- The extension of `2` is not the list `[0, 1, 2, 3]` (negative instance). -/
example : loopGraph.extension 0 3 2 ≠ [0, 1, 2, 3] := by
  rw [extension_two]
  decide

/-- Entries of the `s`-dominator tree path are the `s`-dominators. -/
example : 1 ∈ loopGraph.sDomTreePath 0 2 ↔ loopGraph.SDominates 0 1 2 :=
  loopGraph_isSTGraph.mem_sDomTreePath_iff 1 2

/-- `2` is no entry of the `t`-dominator tree path of `0`, as it does not `t`-dominate `0`. -/
example : 2 ∉ loopGraph.tDomTreePath 3 0 := fun h =>
  not_tDom_two_zero ((loopGraph_isSTGraph.mem_tDomTreePath_iff 2 0).1 h)

/-- The walk `0 → 1 → 2 → 1 → 3` through `2` contains the extension of `2`. -/
example : loopGraph.extension 0 3 2 <+ [0, 1, 2, 1, 3] :=
  loopGraph_isSTGraph.extension_sublist ⟨by decide, rfl, rfl⟩ (by decide)

/-- `[1, 1]` is a sequence: `[1]` is a path from `1` to `1` (positive instance). -/
example : loopGraph.IsSequence [1, 1] :=
  List.isChain_pair.2 ⟨[1], ⟨by decide, rfl, rfl⟩, by decide⟩

/-- `[3, 0]` is no sequence: `3` does not reach `0` (negative instance). -/
example : ¬ loopGraph.IsSequence [3, 0] := fun h => by
  obtain ⟨p, hp⟩ := List.isChain_pair.1 h
  exact not_reaches_three_zero (reflTransGen_iff_exists_isWalkBetween.2 ⟨p, hp.1⟩)

/-- One walk through every vertex is a walk cover of all vertices (positive instance). -/
theorem cover_univ : loopGraph.IsWalkCover 0 3 Set.univ {[0, 1, 2, 1, 3]} := by
  refine ⟨fun w hw => ?_, fun c _ => ⟨[0, 1, 2, 1, 3], rfl, by fin_cases c <;> decide⟩⟩
  rw [Set.mem_singleton_iff.1 hw]
  exact ⟨by decide, rfl, rfl⟩

/-- `{[0, 1, 3]}` misses `2` (negative instance of `IsWalkCover`). -/
example : ¬ loopGraph.IsWalkCover 0 3 {2} {[0, 1, 3]} := fun h => by
  obtain ⟨w, hw, h2⟩ := h.2 2 rfl
  rw [Set.mem_singleton_iff.1 hw] at h2
  exact absurd h2 (by decide)

/-- No set of walks covers `{2}` in `strandGraph` (negative instance). -/
example (P : Set (List (Fin 4))) : ¬ strandGraph.IsWalkCover 0 1 {2} P := fun h => by
  obtain ⟨w, hw, h2⟩ := h.2 2 rfl
  obtain ⟨l, r, rfl⟩ := List.append_of_mem h2
  exact strand_not_reaches (reflTransGen_iff_exists_isWalkBetween.2 ⟨_, walk_suffix (h.1 _ hw)⟩)

/-- Every vertex set of an `s`-`t` graph has a walk cover. -/
example : ∃ P, loopGraph.IsWalkCover 0 3 {1, 2} P :=
  loopGraph_isSTGraph.exists_isWalkCover _

/-- `[1, 2, 1]` is `{2}`-safe: it is a subsequence of the extension of `2` (positive instance of
`IsSafe`, through the characterization). -/
example : loopGraph.IsSafe 0 3 {2} [1, 2, 1] :=
  (loopGraph_isSTGraph.isSafe_iff _ _).2 ⟨2, rfl, by rw [extension_two]; decide⟩

/-- `[1, 1]` is safe for walk covers of all vertices. -/
example : loopGraph.IsSafe 0 3 Set.univ [1, 1] :=
  (loopGraph_isSTGraph.isSafe_univ_iff _).2 ⟨2, by rw [extension_two]; decide⟩

/-- `[2, 2]` is not safe: the cover by `0 → 1 → 2 → 1 → 3` visits `2` once (negative instance). -/
example : ¬ loopGraph.IsSafe 0 3 Set.univ [2, 2] := fun h => by
  obtain ⟨w, hw, hX⟩ := h.2 _ cover_univ
  rw [Set.mem_singleton_iff.1 hw] at hX
  exact absurd hX (by decide)

/-- `[1, 1]` is not `{1}`-safe: the cover by `0 → 1 → 3` visits `1` once (negative instance). -/
example : ¬ loopGraph.IsSafe 0 3 {1} [1, 1] := fun h => by
  have hcov : loopGraph.IsWalkCover 0 3 {1} {[0, 1, 3]} := by
    refine ⟨fun w hw => ?_, fun c hc => ⟨[0, 1, 3], rfl, ?_⟩⟩
    · rw [Set.mem_singleton_iff.1 hw]
      exact ⟨by decide, rfl, rfl⟩
    · rw [Set.mem_singleton_iff.1 hc]
      decide
  obtain ⟨w, hw, hX⟩ := h.2 _ hcov
  rw [Set.mem_singleton_iff.1 hw] at hX
  exact absurd hX (by decide)

/-! ### Parents and ancestors in the dominator trees -/

theorem tParent_two : loopGraph.tParent 3 2 = 1 :=
  ((loopGraph_isSTGraph.isImmTDominator_tParent_iff (by decide) 1).1 immT_one_two).symm

theorem tParent_one : loopGraph.tParent 3 1 = 3 :=
  ((loopGraph_isSTGraph.isImmTDominator_tParent_iff (by decide) 3).1 immT_three_one).symm

theorem tParent_zero : loopGraph.tParent 3 0 = 1 :=
  ((loopGraph_isSTGraph.isImmTDominator_tParent_iff (by decide) 1).1 immT_one_zero).symm

/-- The parent of `2` in the `t`-dominator tree is not `3` (negative instance). -/
example : loopGraph.tParent 3 2 ≠ 3 := by
  rw [tParent_two]
  decide

/-- The sink is its own parent. -/
example : loopGraph.tParent 3 3 = 3 := tParent_self 3

theorem domT_zero_two : loopGraph.domT 3 0 2 = 3 := by
  simp only [domT, Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id,
    tParent_zero, tParent_one]

/-- Past the root, `domT` stays at `3`. -/
example : loopGraph.domT 3 2 5 = 3 := by
  simp only [domT, Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id,
    tParent_two, tParent_one, tParent_self]

/-- `domT 3 2 1` is the parent `1`, not `2` (positive and negative instances). -/
example : loopGraph.domT 3 2 1 = 1 ∧ loopGraph.domT 3 2 1 ≠ 2 := by
  simp only [domT, Function.iterate_one, tParent_two]
  decide

/-- `0` is the second ancestor of `2` in the `s`-dominator tree (positive instance). -/
theorem anc_zero_two : loopGraph.IsSDomAncestor 0 2 0 2 :=
  ⟨1, immS_zero_one, 2, immS_one_two, rfl⟩

theorem anc_zero_one : loopGraph.IsSDomAncestor 0 1 0 1 :=
  ⟨1, immS_zero_one, rfl⟩

/-- `0` is not the parent of `2` in the `s`-dominator tree (negative instance). -/
example : ¬ loopGraph.IsSDomAncestor 0 1 0 2 := by
  rintro ⟨w, hw, rfl⟩
  exact not_immS_zero_two hw

/-- The lemma at `k = 2`: the second `t`-ancestor `3` of `0` `t`-dominates `2`, and `2` does not
`t`-dominate `0`. -/
example : loopGraph.TDominates 3 3 2 ∧ ¬ loopGraph.TDominates 3 2 0 := by
  have h := loopGraph_isSTGraph.tDominates_domT_of_isSDomAncestor anc_zero_two
  rw [domT_zero_two] at h
  exact ⟨h.1, fun h' => absurd (h.2 h') (by decide)⟩

/-- The lemma at `k = 1` with equality: `1` `t`-dominates `0` and equals `domT 3 0 1`. -/
example : (1 : Fin 4) = loopGraph.domT 3 0 1 :=
  (loopGraph_isSTGraph.tDominates_domT_of_isSDomAncestor anc_zero_one).2 tDom_one_zero

end MathlibExtTest.Combinatorics.Digraph.WalkCoverSafeSequences
