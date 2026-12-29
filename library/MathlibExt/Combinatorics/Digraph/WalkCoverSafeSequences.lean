/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Common
import MathlibExt.Combinatorics.Graph.ConsistentSubgraphs

/-!
# Safe sequences of walk covers via dominators

Let `G` be an `s`-`t` graph (`Digraph.IsSTGraph`): a digraph, so with no parallel arcs and with
self-loops allowed, in which `s` is the unique source, `t` is the unique sink, every vertex is
reachable from `s`, and every vertex reaches `t`; cycles are allowed. Reachability is
`Relation.ReflTransGen G.Adj`. Walks and paths are lists of vertices (`Digraph.IsWalkBetween`,
`Digraph.IsPathBetween`). For a set `C` of vertices, a
`C`-walk cover is a set of walks from `s` to `t` that together visit every vertex of `C`
(`Digraph.IsWalkCover`). A sequence is a list of vertices in which consecutive entries are joined
by paths (`Digraph.IsSequence`), and it is `C`-safe (`Digraph.IsSafe`) when every `C`-walk cover
contains a walk having it as a subsequence; subsequences are `List.Sublist`, written `X <+ w`.

A vertex `u` `s`-dominates `v` when every path from `s` to `v` contains `u`, and `t`-dominates
`v` when every path from `v` to `t` contains `u`. In an `s`-`t` graph, the `s`-dominator tree
has root `s` and gives each non-root vertex its immediate `s`-dominator as parent; the
`t`-dominator tree is defined in the same way from `t`. The extension `Digraph.extension` of a
vertex `v` is the path from `s` down to `v` in the `s`-dominator tree followed by the path from
`v` up to `t` in the `t`-dominator tree, with `v` written once.

## Main results

* `Digraph.reflTransGen_iff_exists_isWalkBetween`: `Relation.ReflTransGen G.Adj u v` holds if and
  only if `G` has a walk from `u` to `v`.
* `Digraph.IsSTGraph.isSDomTreePath_iff`, `Digraph.IsSTGraph.isTDomTreePath_iff`: in an `s`-`t`
  graph, every vertex `v` has exactly one path from `s` to `v` in the `s`-dominator tree and
  exactly one path from `v` to `t` in the `t`-dominator tree.
* `Digraph.IsSTGraph.mem_sDomTreePath_iff`, `Digraph.IsSTGraph.mem_tDomTreePath_iff`: in an
  `s`-`t` graph, the entries of these tree paths are the `s`-dominators and the `t`-dominators of
  `v`.
* `Digraph.IsSTGraph.exists_isWalkCover`: in an `s`-`t` graph, every set of vertices has a
  walk cover.
* `Digraph.IsSTGraph.extension_sublist`: in an `s`-`t` graph, every walk from `s` to `t` through
  `v` contains the extension of `v` as a subsequence.
* `Digraph.IsSTGraph.isSafe_iff`: in an `s`-`t` graph, for every set `C` of vertices, a list of
  vertices is `C`-safe if and only if it is a subsequence of the extension of some vertex of `C`.
* `Digraph.IsSTGraph.isSafe_univ_iff`: the case in which `C` is the set of all vertices.
* `Digraph.IsSTGraph.tDominates_domT_of_isSDomAncestor`: in an `s`-`t` graph, if `u` is the
  `k`-th ancestor of `v` in the `s`-dominator tree, then the `k`-th ancestor of `u` in the
  `t`-dominator tree `t`-dominates `v`, and `v` `t`-dominates `u` only if `v` is that ancestor.

## Conventions

* The one-entry list `[u]` is the walk and the path of length zero from `u` to `u`.
* `Digraph.sDomTreePath` and `Digraph.tDomTreePath` choose a tree path when one exists and are
  `[]` otherwise. `Digraph.extension` drops the first entry of the `t`-dominator tree path,
  following the source's concatenation of sequences, which writes a shared vertex once.
* The reversed digraph `Digraph.reverse` turns facts about `s`-domination into facts about
  `t`-domination inside the proofs.
* `Digraph.tParent` takes the value `t` at a vertex without an immediate `t`-dominator, and
  `Digraph.domT` iterates it; this matches the source's convention that `dom_t(u, k)` is `t`
  once `k` exceeds the number of strict `t`-dominators of `u`.

## References

* F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via
  Dominators", arXiv:2511.19153 (2025): Section 2 (definitions of `s`-`t` graphs, walks, paths,
  walk covers, sequences, safety, dominators, dominator trees and extensions) and Section 3
  (Theorem 1, Lemma 1 and Theorem 4).
-/

@[expose] public section

namespace Digraph

open scoped List

variable {V : Type*} (G : Digraph V)

/-- **Walk between two vertices.** `G.IsWalkBetween u v w` says that the list `w` of vertices
begins with `u`, ends with `v`, and that every two consecutive entries `a, b` of `w` satisfy
`G.Adj a b`. Vertices and arcs may repeat. The one-entry list `[u]` is the walk of length zero
from `u` to `u`, and the empty list has no first entry, so it is no walk.

Source: F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via
Dominators", arXiv:2511.19153 (2025), Section 2. -/
def IsWalkBetween (u v : V) (w : List V) : Prop :=
  w.IsChain G.Adj ∧ w.head? = some u ∧ w.getLast? = some v

/-- **Path between two vertices.** `G.IsPathBetween u v p` says that `p` is a walk of `G` from
`u` to `v` (`G.IsWalkBetween u v p`) whose entries are pairwise distinct (`p.Nodup`).

Source: F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via
Dominators", arXiv:2511.19153 (2025), Section 2. -/
def IsPathBetween (u v : V) (p : List V) : Prop :=
  G.IsWalkBetween u v p ∧ p.Nodup

/-- **`s`-`t` graph.** `G.IsSTGraph s t` says that `s` is the unique source of `G` (no arc
enters `s`, and every vertex that no arc enters is `s`), that `t` is the unique sink of `G` (no
arc leaves `t`, and every vertex that no arc leaves is `t`), that every vertex is reachable from
`s`, and that every vertex reaches `t`, reachability being `Relation.ReflTransGen G.Adj`. As a
`Digraph`, `G` has no parallel arcs and may have self-loops and cycles.

Source: F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via
Dominators", arXiv:2511.19153 (2025), Section 2 (`s`-`t` graphs, and dominator trees with the
same vertex set as `G`). -/
structure IsSTGraph (s t : V) : Prop where
  -- No arc enters `s`.
  source : ∀ x, ¬ G.Adj x s
  -- Every vertex that no arc enters is `s`.
  source_unique : ∀ v, (∀ x, ¬ G.Adj x v) → v = s
  -- No arc leaves `t`.
  sink : ∀ x, ¬ G.Adj t x
  -- Every vertex that no arc leaves is `t`.
  sink_unique : ∀ v, (∀ x, ¬ G.Adj v x) → v = t
  -- Every vertex is reachable from `s`.
  reaches_from_source : ∀ v, Relation.ReflTransGen G.Adj s v
  -- Every vertex reaches `t`.
  reaches_to_sink : ∀ v, Relation.ReflTransGen G.Adj v t

/-- **`s`-domination.** `G.SDominates s u v` says that every path of `G` from `s` to `v`
contains `u`. When `G` has no path from `s` to `v`, every vertex `s`-dominates `v`.

Source: F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via
Dominators", arXiv:2511.19153 (2025), Section 2. -/
def SDominates (s u v : V) : Prop :=
  ∀ p, G.IsPathBetween s v p → u ∈ p

/-- **`t`-domination.** `G.TDominates t u v` says that every path of `G` from `v` to `t`
contains `u`. When `G` has no path from `v` to `t`, every vertex `t`-dominates `v`.

Source: F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via
Dominators", arXiv:2511.19153 (2025), Section 2. -/
def TDominates (t u v : V) : Prop :=
  ∀ p, G.IsPathBetween v t p → u ∈ p

/-- **Immediate `s`-dominator.** `G.IsImmSDominator s u v` says that `u ≠ v`, that `u`
`s`-dominates `v`, and that every vertex `w ≠ v` that `s`-dominates `v` also `s`-dominates `u`.
When every vertex of `G` is reachable from `s`, this is the parent relation of the
`s`-dominator tree: `u` is the parent of `v`.

Source: F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via
Dominators", arXiv:2511.19153 (2025), Section 2. -/
def IsImmSDominator (s u v : V) : Prop :=
  u ≠ v ∧ G.SDominates s u v ∧ ∀ w, w ≠ v → G.SDominates s w v → G.SDominates s w u

/-- **Immediate `t`-dominator.** `G.IsImmTDominator t u v` says that `u ≠ v`, that `u`
`t`-dominates `v`, and that every vertex `w ≠ v` that `t`-dominates `v` also `t`-dominates `u`.
When every vertex of `G` reaches `t`, this is the parent relation of the `t`-dominator tree: `u`
is the parent of `v`.

Source: F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via
Dominators", arXiv:2511.19153 (2025), Section 2. -/
def IsImmTDominator (t u v : V) : Prop :=
  u ≠ v ∧ G.TDominates t u v ∧ ∀ w, w ≠ v → G.TDominates t w v → G.TDominates t w u

/-- **Path in the `s`-dominator tree.** `G.IsSDomTreePath s v L` says that the list `L` begins
with `s`, ends with `v`, and that each entry of `L` is the immediate `s`-dominator of the next
one (`L.IsChain (G.IsImmSDominator s)`). When every vertex of `G` is reachable from `s`, `L`
runs from the root `s` down to `v` in the `s`-dominator tree.

Source: F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via
Dominators", arXiv:2511.19153 (2025), Section 2. -/
def IsSDomTreePath (s v : V) (L : List V) : Prop :=
  L.head? = some s ∧ L.getLast? = some v ∧ L.IsChain (G.IsImmSDominator s)

/-- **Path in the `t`-dominator tree.** `G.IsTDomTreePath t v L` says that the list `L` begins
with `v`, ends with `t`, and that each entry of `L` after the first is the immediate
`t`-dominator of the entry before it. When every vertex of `G` reaches `t`, `L` runs from `v` up
to the root `t` in the `t`-dominator tree.

Source: F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via
Dominators", arXiv:2511.19153 (2025), Section 2. -/
def IsTDomTreePath (t v : V) (L : List V) : Prop :=
  L.head? = some v ∧ L.getLast? = some t ∧ L.IsChain fun a b => G.IsImmTDominator t b a

open Classical in
/-- **The `s`-dominator tree path of a vertex.** `G.sDomTreePath s v` is a list `L` with
`G.IsSDomTreePath s v L`, chosen by `Classical.choose`, and it is `[]` when no such list
exists.

Source: F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via
Dominators", arXiv:2511.19153 (2025), Section 2. -/
noncomputable def sDomTreePath (s v : V) : List V :=
  if h : ∃ L, G.IsSDomTreePath s v L then h.choose else []

open Classical in
/-- **The `t`-dominator tree path of a vertex.** `G.tDomTreePath t v` is a list `L` with
`G.IsTDomTreePath t v L`, chosen by `Classical.choose`, and it is `[]` when no such list
exists.

Source: F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via
Dominators", arXiv:2511.19153 (2025), Section 2. -/
noncomputable def tDomTreePath (t v : V) : List V :=
  if h : ∃ L, G.IsTDomTreePath t v L then h.choose else []

/-- **Extension of a vertex.** `G.extension s t v` is the list
`G.sDomTreePath s v ++ (G.tDomTreePath t v).tail`. When every vertex of `G` is reachable from
`s` and reaches `t`, it is the path from `s` down to `v` in the `s`-dominator tree followed by
the path from `v` up to `t` in the `t`-dominator tree without its first entry, as the source's
concatenation of sequences writes a shared vertex once.

Source: F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via
Dominators", arXiv:2511.19153 (2025), Section 2. -/
noncomputable def extension (s t v : V) : List V :=
  G.sDomTreePath s v ++ (G.tDomTreePath t v).tail

/-- **Sequence of vertices.** `G.IsSequence X` says that for every two consecutive entries
`a, b` of the list `X`, the digraph `G` has a path from `a` to `b`. The empty list and every
one-entry list are sequences.

Source: F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via
Dominators", arXiv:2511.19153 (2025), Section 2. -/
def IsSequence (X : List V) : Prop :=
  X.IsChain fun a b => ∃ p, G.IsPathBetween a b p

/-- **Walk cover of a vertex set.** For `C : Set V`, `G.IsWalkCover s t C P` says that every
list in `P` is a walk of `G` from `s` to `t` and that every vertex of `C` is an entry of some
walk in `P`; `P` is then a `C`-walk cover.

Source: F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via
Dominators", arXiv:2511.19153 (2025), Section 2. -/
def IsWalkCover (s t : V) (C : Set V) (P : Set (List V)) : Prop :=
  (∀ w ∈ P, G.IsWalkBetween s t w) ∧ ∀ c ∈ C, ∃ w ∈ P, c ∈ w

/-- **Safe sequence for walk covers.** For `C : Set V`, `G.IsSafe s t C X` says that `X` is a
sequence of `G` (`G.IsSequence X`) and that every `C`-walk cover `P` of `G` contains a walk `w`
with `X <+ w`, that is, with `X` obtained from `w` by deleting entries (`List.Sublist`); `X` is
then a `C`-safe sequence.

Source: F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via
Dominators", arXiv:2511.19153 (2025), Section 2. -/
def IsSafe (s t : V) (C : Set V) (X : List V) : Prop :=
  G.IsSequence X ∧ ∀ P, G.IsWalkCover s t C P → ∃ w ∈ P, X <+ w

open Classical in
/-- **Parent in the `t`-dominator tree.** `G.tParent t u` is a vertex `w` with
`G.IsImmTDominator t w u`, chosen by `Classical.choose`, and it is `t` when no such vertex
exists.

Source: F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via
Dominators", arXiv:2511.19153 (2025), Section 2. -/
noncomputable def tParent (t u : V) : V :=
  if h : ∃ w, G.IsImmTDominator t w u then h.choose else t

/-- **Iterated parent in the `t`-dominator tree.** `G.domT t u k` is `(G.tParent t)^[k] u`, the
`k`-fold iterate of `G.tParent t` at `u`, so `G.domT t u 0 = u`. When every vertex of `G`
reaches `t`, it encodes the source's `dom_t(u, k)`, the `k`-th ancestor of `u` in the
`t`-dominator tree; the value `t` of `G.tParent t` at vertices without an immediate
`t`-dominator stands for the source's convention that `dom_t(u, k)` defaults to `t`.

Source: F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via
Dominators", arXiv:2511.19153 (2025), Section 2. -/
noncomputable def domT (t u : V) (k : ℕ) : V :=
  (G.tParent t)^[k] u

/-- **Ancestor in the `s`-dominator tree.** For `k = 0`, `G.IsSDomAncestor s k u v` means
`u = v`; for `k + 1`, it means that `G.IsImmSDominator s u w` and `G.IsSDomAncestor s k w v`
for some vertex `w`. When every vertex of `G` is reachable from `s`, it says that `u` is the
`k`-th ancestor of `v` in the `s`-dominator tree.

Source: F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via
Dominators", arXiv:2511.19153 (2025), Sections 2 and 3. -/
def IsSDomAncestor (s : V) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ w, G.IsImmSDominator s u w ∧ IsSDomAncestor s k w v

variable {G}

/-! ### Lists -/

section Lists

variable {α : Type*}

private theorem prefix_sub (l₁ l₂ : List α) (x : α) : l₁ ++ [x] <+ l₁ ++ x :: l₂ := by
  simp

private theorem suffix_sub (l₁ l₂ : List α) (x : α) : x :: l₂ <+ l₁ ++ x :: l₂ :=
  List.sublist_append_right l₁ _

private theorem nodup_append_mem {l₁ l₂ : List α} {a : α} (h : (l₁ ++ l₂).Nodup)
    (h₁ : a ∈ l₁) (h₂ : a ∈ l₂) : False :=
  (List.nodup_append.1 h).2.2 a h₁ a h₂ rfl

private theorem pairwise_of_forall_append {R : α → α → Prop} {l : List α}
    (h : ∀ l₁ a l₂, l = l₁ ++ a :: l₂ → ∀ b ∈ l₂, R a b) : l.Pairwise R := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x l ih =>
    refine List.pairwise_cons.2 ⟨fun b hb => h [] x l rfl b hb, ih fun l₁ a l₂ e b hb => ?_⟩
    exact h (x :: l₁) a l₂ (by rw [e]; rfl) b hb

end Lists

/-! ### Walks and paths -/

section Walks

variable {s t u v x : V} {w w₁ w₂ p : List V}

/-- **Reachability as a walk.** For vertices `u, v` of a digraph `G`,
`Relation.ReflTransGen G.Adj u v` holds if and only if `G` has a walk from `u` to `v`
(`∃ w, G.IsWalkBetween u v w`).

Source: F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via
Dominators", arXiv:2511.19153 (2025), Section 2. -/
theorem reflTransGen_iff_exists_isWalkBetween :
    Relation.ReflTransGen G.Adj u v ↔ ∃ w, G.IsWalkBetween u v w := by
  constructor
  · intro h
    obtain ⟨l, hc, hl⟩ := List.exists_isChain_cons_of_relationReflTransGen h
    exact ⟨u :: l, hc, rfl, by rw [List.getLast?_eq_some_getLast (List.cons_ne_nil u l), hl]⟩
  · rintro ⟨w, hc, hh, hl⟩
    obtain ⟨w', rfl⟩ := List.head?_eq_some_iff.1 hh
    refine List.relationReflTransGen_of_exists_isChain_cons w' hc ?_
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil u w')] at hl
    exact Option.some.inj hl

private theorem walk_ne_nil (h : G.IsWalkBetween u v w) : w ≠ [] := by
  rintro rfl
  simp [IsWalkBetween] at h

private theorem walk_head_mem (h : G.IsWalkBetween u v w) : u ∈ w := by
  obtain ⟨ys, rfl⟩ := List.head?_eq_some_iff.1 h.2.1
  simp

private theorem walk_last_mem (h : G.IsWalkBetween u v w) : v ∈ w := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 h.2.2
  simp

private theorem path_singleton (u : V) : G.IsPathBetween u u [u] := by
  simp [IsPathBetween, IsWalkBetween]

private theorem walk_append (h₁ : G.IsWalkBetween u v w₁) (h₂ : G.IsWalkBetween v x w₂) :
    G.IsWalkBetween u x (w₁ ++ w₂.tail) := by
  obtain ⟨c₁, hh₁, hl₁⟩ := h₁
  obtain ⟨c₂, hh₂, hl₂⟩ := h₂
  obtain ⟨w₂', rfl⟩ := List.head?_eq_some_iff.1 hh₂
  obtain ⟨w₁', rfl⟩ := List.getLast?_eq_some_iff.1 hl₁
  have e : w₁' ++ [v] ++ (v :: w₂').tail = w₁' ++ v :: w₂' := by simp
  rw [e]
  refine ⟨List.isChain_split.2 ⟨c₁, c₂⟩, ?_, ?_⟩
  · simpa [List.head?_append] using hh₁
  · rw [List.getLast?_append, hl₂]
    simp

private theorem walk_of_append {l r : List V} (h : G.IsWalkBetween u v (l ++ x :: r)) :
    G.IsWalkBetween u x (l ++ [x]) ∧ G.IsWalkBetween x v (x :: r) := by
  obtain ⟨c, hh, hl⟩ := h
  refine ⟨⟨(List.isChain_split.1 c).1, ?_, by simp⟩, ⟨(List.isChain_split.1 c).2, by simp, ?_⟩⟩
  · simpa [List.head?_append] using hh
  · simpa [List.getLast?_append] using hl

private theorem walk_split (h : G.IsWalkBetween u v w) (hx : x ∈ w) :
    ∃ w₁ w₂, w = w₁ ++ x :: w₂ ∧ G.IsWalkBetween u x (w₁ ++ [x]) ∧
      G.IsWalkBetween x v (x :: w₂) := by
  obtain ⟨w₁, w₂, rfl⟩ := List.append_of_mem hx
  exact ⟨w₁, w₂, rfl, walk_of_append h⟩

private theorem path_of_append {l r : List V} (h : G.IsPathBetween u v (l ++ x :: r)) :
    G.IsPathBetween u x (l ++ [x]) ∧ G.IsPathBetween x v (x :: r) :=
  ⟨⟨(walk_of_append h.1).1, List.Nodup.sublist (prefix_sub l r x) h.2⟩,
    ⟨(walk_of_append h.1).2, List.Nodup.sublist (suffix_sub l r x) h.2⟩⟩

private theorem path_split (h : G.IsPathBetween u v p) (hx : x ∈ p) :
    ∃ p₁ p₂, p = p₁ ++ x :: p₂ ∧ G.IsPathBetween u x (p₁ ++ [x]) ∧
      G.IsPathBetween x v (x :: p₂) := by
  obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem hx
  exact ⟨p₁, p₂, rfl, path_of_append h⟩

/-- Every directed walk contains a simple path with the same endpoints as a sublist. -/
theorem IsWalkBetween.exists_isPathBetween_sublist (h : G.IsWalkBetween u v w) :
    ∃ p, G.IsPathBetween u v p ∧ p <+ w := by
  induction w generalizing u with
  | nil => exact absurd rfl (walk_ne_nil h)
  | cons a l ih =>
    obtain ⟨c, hh, hl⟩ := h
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases l with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      subst hl
      exact ⟨[a], path_singleton a, List.Sublist.refl _⟩
    | cons b l =>
      have hab : G.Adj a b := (List.isChain_cons_cons.1 c).1
      have hw : G.IsWalkBetween b v (b :: l) :=
        ⟨(List.isChain_cons_cons.1 c).2, by simp, by simpa using hl⟩
      obtain ⟨q, hq, hql⟩ := ih hw
      by_cases ha : a ∈ q
      · obtain ⟨q₁, q₂, rfl, -, hq₂⟩ := path_split hq ha
        refine ⟨a :: q₂, hq₂, List.cons_sublist_cons.2 ?_⟩
        exact ((List.sublist_cons_self a q₂).trans (suffix_sub q₁ q₂ a)).trans hql
      · obtain ⟨q', rfl⟩ := List.head?_eq_some_iff.1 hq.1.2.1
        refine ⟨a :: b :: q', ⟨⟨List.isChain_cons_cons.2 ⟨hab, hq.1.1⟩, by simp, ?_⟩,
          List.nodup_cons.2 ⟨ha, hq.2⟩⟩, List.cons_sublist_cons.2 hql⟩
        simpa using hq.1.2.2

private theorem reaches_exists_path (h : Relation.ReflTransGen G.Adj u v) :
    ∃ p, G.IsPathBetween u v p := by
  obtain ⟨w, hw⟩ := reflTransGen_iff_exists_isWalkBetween.1 h
  obtain ⟨p, hp, -⟩ := IsWalkBetween.exists_isPathBetween_sublist hw
  exact ⟨p, hp⟩

private theorem walk_pairwise_reaches (hw : G.IsWalkBetween u v w) :
    w.Pairwise (Relation.ReflTransGen G.Adj) := by
  apply pairwise_of_forall_append
  intro l₁ a l₂ he b hb
  obtain ⟨l₃, l₄, rfl⟩ := List.append_of_mem hb
  refine reflTransGen_iff_exists_isWalkBetween.2
    ⟨a :: l₃ ++ [b], hw.1.infix ⟨l₁, l₄, ?_⟩, by simp, ?_⟩
  · rw [he]
    simp
  rw [List.getLast?_append]
  simp

end Walks

/-! ### Dominators -/

section Dominators

variable {s t u v w a b : V} {p : List V}

private theorem sDom_refl (s v : V) : G.SDominates s v v := fun _ hp => walk_last_mem hp.1

private theorem sDom_source (s v : V) : G.SDominates s s v := fun _ hp => walk_head_mem hp.1

private theorem tDom_refl (t v : V) : G.TDominates t v v := fun _ hp => walk_head_mem hp.1

private theorem tDom_sink (t v : V) : G.TDominates t t v := fun _ hp => walk_last_mem hp.1

private theorem sDom_trans (hab : G.SDominates s a b) (hbc : G.SDominates s b v) :
    G.SDominates s a v := by
  intro q hq
  obtain ⟨q₁, q₂, rfl, h₁, -⟩ := path_split hq (hbc q hq)
  exact (prefix_sub q₁ q₂ b).subset (hab _ h₁)

private theorem tDom_trans (hab : G.TDominates t a b) (hbc : G.TDominates t b v) :
    G.TDominates t a v := by
  intro q hq
  obtain ⟨q₁, q₂, rfl, -, h₂⟩ := path_split hq (hbc q hq)
  exact (suffix_sub q₁ q₂ b).subset (hab _ h₂)

/- If `u` strictly `s`-dominates `w`, then no path from `s` to `u` visits `w`. -/
private theorem not_mem_of_sDom {q : List V} (h : G.SDominates s u w) (hne : u ≠ w)
    (hq : G.IsPathBetween s u q) : w ∉ q := by
  intro hw
  obtain ⟨q₁, q₂, rfl, h₁, h₂⟩ := path_split hq hw
  have hu : u ∈ q₁ ++ [w] := h _ h₁
  have hu₁ : u ∈ q₁ := by simpa [hne] using hu
  exact nodup_append_mem hq.2 hu₁ (walk_last_mem h₂.1)

private theorem sDom_antisymm (hr : Relation.ReflTransGen G.Adj s b) (hab : G.SDominates s a b)
    (hba : G.SDominates s b a) : a = b := by
  by_contra hne
  obtain ⟨q, hq⟩ := reaches_exists_path hr
  exact not_mem_of_sDom hba (Ne.symm hne) hq (hab q hq)

private theorem tDom_antisymm (hr : Relation.ReflTransGen G.Adj b t) (hab : G.TDominates t a b)
    (hba : G.TDominates t b a) : a = b := by
  by_contra hne
  obtain ⟨q, hq⟩ := reaches_exists_path hr
  obtain ⟨q₁, q₂, rfl, h₁, h₂⟩ := path_split hq (hab q hq)
  have hb₁ : b ∈ q₁ := by simpa [Ne.symm hne] using walk_head_mem h₁.1
  exact nodup_append_mem hq.2 hb₁ (hba _ h₂)

/- On a path from `s` to `v`, an `s`-dominator of `v` dominates every later entry. -/
private theorem sDom_of_before {p₁ p₂ : List V} {x y : V}
    (hp : G.IsPathBetween s v (p₁ ++ x :: p₂)) (hy : y ∈ p₂) (hx : G.SDominates s x v) :
    G.SDominates s x y := by
  intro q hq
  by_contra hxq
  obtain ⟨p₃, p₄, rfl⟩ := List.append_of_mem hy
  have e : p₁ ++ x :: (p₃ ++ y :: p₄) = (p₁ ++ x :: p₃) ++ y :: p₄ := by simp
  have hsuf := (walk_of_append (e ▸ hp.1)).2
  obtain ⟨r, hr, hrs⟩ := IsWalkBetween.exists_isPathBetween_sublist (walk_append hq.1 hsuf)
  have hxr : x ∈ q ++ p₄ := hrs.subset (hx r hr)
  rcases List.mem_append.1 hxr with h | h
  · exact hxq h
  · have hnd : (x :: (p₃ ++ y :: p₄)).Nodup :=
      List.Nodup.sublist (suffix_sub p₁ _ x) hp.2
    exact (List.nodup_cons.1 hnd).1 (by simp [h])

private theorem path_pairwise (hp : G.IsPathBetween s v p) :
    p.Pairwise fun x y => (G.SDominates s x v → G.SDominates s x y) ∧ ¬ G.SDominates s y x := by
  apply pairwise_of_forall_append
  intro p₁ x p₂ he y hy
  subst he
  refine ⟨sDom_of_before hp hy, fun hyx => ?_⟩
  have hy₁ : y ∈ p₁ ++ [x] := hyx _ (path_of_append hp).1
  have e : p₁ ++ x :: p₂ = (p₁ ++ [x]) ++ p₂ := by simp
  exact nodup_append_mem (e ▸ hp.2) hy₁ hy

/- The `s`-dominators of `v` on a path from `s` to `v` form the `s`-dominator tree path. -/
private theorem filter_isSDomTreePath [DecidablePred fun x => G.SDominates s x v]
    (hp : G.IsPathBetween s v p) :
    G.IsSDomTreePath s v (p.filter fun x => decide (G.SDominates s x v)) := by
  set F := p.filter fun x => decide (G.SDominates s x v) with hF
  have hmem : ∀ x, x ∈ F ↔ G.SDominates s x v := fun x => by
    rw [hF, List.mem_filter, decide_eq_true_iff]
    exact ⟨fun h => h.2, fun h => ⟨h p hp, h⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨p', rfl⟩ := List.head?_eq_some_iff.1 hp.1.2.1
    rw [hF, List.filter_cons_of_pos (by simpa using sDom_source s v)]
    rfl
  · obtain ⟨p', rfl⟩ := List.getLast?_eq_some_iff.1 hp.1.2.2
    rw [hF, List.filter_append, List.filter_cons_of_pos (by simpa using sDom_refl s v)]
    simp
  · have hpw : F.Pairwise fun x y =>
        (G.SDominates s x v → G.SDominates s x y) ∧ ¬ G.SDominates s y x :=
      (path_pairwise hp).sublist List.filter_sublist
    have hnd : F.Nodup := List.Nodup.sublist List.filter_sublist hp.2
    refine List.isChain_iff_forall_rel_of_append_cons_cons.2 fun a b F₁ F₂ e => ?_
    have ha : G.SDominates s a v := (hmem a).1 (by simp [e])
    have hb : G.SDominates s b v := (hmem b).1 (by simp [e])
    rw [e] at hpw hnd
    have hab := (List.pairwise_cons.1 (List.pairwise_append.1 hpw).2.1).1 b (by simp)
    refine ⟨fun h => ?_, hab.1 ha, fun x hxb hx => ?_⟩
    · have := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
      exact this (by simp [h])
    · have hxv : G.SDominates s x v := sDom_trans hx hb
      have hxF : x ∈ F₁ ++ a :: b :: F₂ := e ▸ (hmem x).2 hxv
      simp only [List.mem_append, List.mem_cons] at hxF
      rcases hxF with h | h | h | h
      · exact ((List.pairwise_append.1 hpw).2.2 x h a (by simp)).1 hxv
      · subst h
        exact sDom_refl s x
      · exact absurd h hxb
      · have hbx := (List.pairwise_cons.1
          (List.pairwise_cons.1 (List.pairwise_append.1 hpw).2.1).2).1 x h
        exact absurd hx hbx.2

private theorem no_immS_source (u : V) : ¬ G.IsImmSDominator s u s := by
  rintro ⟨hne, hdom, -⟩
  exact hne (by simpa using hdom [s] (path_singleton s))

private theorem no_immT_sink (u : V) : ¬ G.IsImmTDominator t u t := by
  rintro ⟨hne, hdom, -⟩
  exact hne (by simpa using hdom [t] (path_singleton t))

private theorem immS_unique (hs : ∀ x, Relation.ReflTransGen G.Adj s x)
    (h₁ : G.IsImmSDominator s a v)
    (h₂ : G.IsImmSDominator s b v) : a = b :=
  sDom_antisymm (hs b) (h₂.2.2 a h₁.1 h₁.2.1) (h₁.2.2 b h₂.1 h₂.2.1)

private theorem treePath_unique_aux (hs : ∀ x, Relation.ReflTransGen G.Adj s x) :
    ∀ (R₁ R₂ : List V) (v : V), R₁.head? = some v → R₂.head? = some v →
      R₁.getLast? = some s → R₂.getLast? = some s →
      R₁.IsChain (fun x y => G.IsImmSDominator s y x) →
      R₂.IsChain (fun x y => G.IsImmSDominator s y x) → R₁ = R₂ := by
  intro R₁
  induction R₁ with
  | nil => intro R₂ v h; simp at h
  | cons x R₁ ih =>
    intro R₂ v h₁ h₂ l₁ l₂ c₁ c₂
    simp only [List.head?_cons, Option.some.injEq] at h₁
    subst h₁
    obtain ⟨R₂, rfl⟩ := List.head?_eq_some_iff.1 h₂
    cases R₁ with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at l₁
      subst l₁
      cases R₂ with
      | nil => rfl
      | cons z R₂ => exact absurd (List.isChain_cons_cons.1 c₂).1 (no_immS_source z)
    | cons y R₁ =>
      cases R₂ with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at l₂
        subst l₂
        exact absurd (List.isChain_cons_cons.1 c₁).1 (no_immS_source y)
      | cons z R₂ =>
        have hyz : y = z :=
          immS_unique hs (List.isChain_cons_cons.1 c₁).1 (List.isChain_cons_cons.1 c₂).1
        subst hyz
        rw [ih (y :: R₂) y rfl rfl (by simpa using l₁) (by simpa using l₂)
          (List.isChain_cons_cons.1 c₁).2 (List.isChain_cons_cons.1 c₂).2]

private theorem sTreePath_unique (hs : ∀ x, Relation.ReflTransGen G.Adj s x) {L₁ L₂ : List V}
    (h₁ : G.IsSDomTreePath s v L₁) (h₂ : G.IsSDomTreePath s v L₂) : L₁ = L₂ := by
  have := treePath_unique_aux hs L₁.reverse L₂.reverse v (by simpa using h₁.2.1)
    (by simpa using h₂.2.1) (by simpa using h₁.1) (by simpa using h₂.1)
    (List.isChain_reverse.2 h₁.2.2) (List.isChain_reverse.2 h₂.2.2)
  simpa using this

private theorem sTreePath_eq_filter [DecidablePred fun x => G.SDominates s x v]
    (hs : ∀ x, Relation.ReflTransGen G.Adj s x) (hp : G.IsPathBetween s v p) {L : List V}
    (hL : G.IsSDomTreePath s v L) : L = p.filter fun x => decide (G.SDominates s x v) :=
  sTreePath_unique hs hL (filter_isSDomTreePath hp)

private theorem sTreePath_exists (hs : ∀ x, Relation.ReflTransGen G.Adj s x) (v : V) :
    ∃ L, G.IsSDomTreePath s v L := by
  classical
  obtain ⟨p, hp⟩ := reaches_exists_path (hs v)
  exact ⟨_, filter_isSDomTreePath hp⟩

/-! ### Reversal -/

private theorem rev_walk : G.reverse.IsWalkBetween u v p ↔ G.IsWalkBetween v u p.reverse := by
  simp only [IsWalkBetween, List.head?_reverse, List.getLast?_reverse, List.isChain_reverse]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₃, h₂⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₃, h₂⟩⟩

private theorem rev_path : G.reverse.IsPathBetween u v p ↔ G.IsPathBetween v u p.reverse := by
  simp only [IsPathBetween, rev_walk, List.nodup_reverse]

private theorem rev_reaches :
    Relation.ReflTransGen G.reverse.Adj u v ↔ Relation.ReflTransGen G.Adj v u := by
  rw [reflTransGen_iff_exists_isWalkBetween, reflTransGen_iff_exists_isWalkBetween]
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨q.reverse, rev_walk.1 hq⟩
  · rintro ⟨q, hq⟩
    exact ⟨q.reverse, rev_walk.2 (by simpa using hq)⟩

private theorem rev_sDom : G.reverse.SDominates t u v ↔ G.TDominates t u v := by
  constructor
  · intro h q hq
    simpa using h q.reverse (rev_path.2 (by simpa using hq))
  · intro h q hq
    simpa using h q.reverse (rev_path.1 hq)

private theorem rev_immS : G.reverse.IsImmSDominator t u v ↔ G.IsImmTDominator t u v := by
  simp only [IsImmSDominator, IsImmTDominator, rev_sDom]

private theorem rev_treePath {L : List V} :
    G.reverse.IsSDomTreePath t v L.reverse ↔ G.IsTDomTreePath t v L := by
  simp only [IsSDomTreePath, IsTDomTreePath, List.head?_reverse, List.getLast?_reverse,
    List.isChain_reverse, rev_immS]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨h₂, h₁, h₃⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨h₂, h₁, h₃⟩⟩

private theorem immT_unique (ht : ∀ x, Relation.ReflTransGen G.Adj x t)
    (h₁ : G.IsImmTDominator t a v)
    (h₂ : G.IsImmTDominator t b v) : a = b :=
  immS_unique (G := G.reverse) (fun x => rev_reaches.2 (ht x)) (rev_immS.2 h₁) (rev_immS.2 h₂)

private theorem tTreePath_unique (ht : ∀ x, Relation.ReflTransGen G.Adj x t) {L₁ L₂ : List V}
    (h₁ : G.IsTDomTreePath t v L₁) (h₂ : G.IsTDomTreePath t v L₂) : L₁ = L₂ := by
  have := sTreePath_unique (G := G.reverse) (fun x => rev_reaches.2 (ht x))
    (rev_treePath.2 h₁) (rev_treePath.2 h₂)
  simpa using this

private theorem filter_isTDomTreePath [DecidablePred fun x => G.TDominates t x v]
    (hq : G.IsPathBetween v t p) :
    G.IsTDomTreePath t v (p.filter fun x => decide (G.TDominates t x v)) := by
  classical
  have h := filter_isSDomTreePath (G := G.reverse) (s := t) (v := v) (p := p.reverse)
    (rev_path.2 (by simpa using hq))
  simp only [rev_sDom, List.filter_reverse] at h
  exact rev_treePath.1 h

private theorem tTreePath_exists (ht : ∀ x, Relation.ReflTransGen G.Adj x t) (v : V) :
    ∃ L, G.IsTDomTreePath t v L := by
  classical
  obtain ⟨q, hq⟩ := reaches_exists_path (ht v)
  exact ⟨_, filter_isTDomTreePath hq⟩

private theorem sDomTreePath_spec (hs : ∀ x, Relation.ReflTransGen G.Adj s x) (v : V) :
    G.IsSDomTreePath s v (G.sDomTreePath s v) := by
  unfold sDomTreePath
  split_ifs with h
  · exact h.choose_spec
  · exact absurd (sTreePath_exists hs v) h

private theorem tDomTreePath_spec (ht : ∀ x, Relation.ReflTransGen G.Adj x t) (v : V) :
    G.IsTDomTreePath t v (G.tDomTreePath t v) := by
  unfold tDomTreePath
  split_ifs with h
  · exact h.choose_spec
  · exact absurd (tTreePath_exists ht v) h

/-- **Existence and uniqueness of the `s`-dominator tree path.** Let `G` be an `s`-`t` graph
(`G.IsSTGraph s t`: `s` is the unique source and `t` the unique sink of `G`, every vertex is
reachable from `s`, and every vertex reaches `t`), let `v` be a vertex and `L` a list of
vertices. Then `L` begins with `s`, ends with `v`, and lists each immediate `s`-dominator before
the vertex it immediately dominates (`G.IsSDomTreePath s v L`) if and only if
`L = G.sDomTreePath s v`.

Source: F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via
Dominators", arXiv:2511.19153 (2025), Section 2. -/
theorem IsSTGraph.isSDomTreePath_iff (hG : G.IsSTGraph s t) (v : V) (L : List V) :
    G.IsSDomTreePath s v L ↔ L = G.sDomTreePath s v := by
  constructor
  · intro h
    exact sTreePath_unique hG.reaches_from_source h (sDomTreePath_spec hG.reaches_from_source v)
  · rintro rfl
    exact sDomTreePath_spec hG.reaches_from_source v

/-- **Existence and uniqueness of the `t`-dominator tree path.** Let `G` be an `s`-`t` graph
(`G.IsSTGraph s t`: `s` is the unique source and `t` the unique sink of `G`, every vertex is
reachable from `s`, and every vertex reaches `t`), let `v` be a vertex and `L` a list of
vertices. Then `L` begins with `v`, ends with `t`, and lists after each entry its immediate
`t`-dominator (`G.IsTDomTreePath t v L`) if and only if `L = G.tDomTreePath t v`.

Source: F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via
Dominators", arXiv:2511.19153 (2025), Section 2. -/
theorem IsSTGraph.isTDomTreePath_iff (hG : G.IsSTGraph s t) (v : V) (L : List V) :
    G.IsTDomTreePath t v L ↔ L = G.tDomTreePath t v := by
  constructor
  · intro h
    exact tTreePath_unique hG.reaches_to_sink h (tDomTreePath_spec hG.reaches_to_sink v)
  · rintro rfl
    exact tDomTreePath_spec hG.reaches_to_sink v

private theorem sDomTreePath_eq_filter [DecidablePred fun x => G.SDominates s x v]
    (hG : G.IsSTGraph s t) (hp : G.IsPathBetween s v p) :
    G.sDomTreePath s v = p.filter fun x => decide (G.SDominates s x v) :=
  ((hG.isSDomTreePath_iff v _).1 (filter_isSDomTreePath hp)).symm

private theorem tDomTreePath_eq_filter [DecidablePred fun x => G.TDominates t x v]
    (hG : G.IsSTGraph s t) (hq : G.IsPathBetween v t p) :
    G.tDomTreePath t v = p.filter fun x => decide (G.TDominates t x v) :=
  ((hG.isTDomTreePath_iff v _).1 (filter_isTDomTreePath hq)).symm

/-- **Ancestors in the `s`-dominator tree are the `s`-dominators.** Let `G` be an `s`-`t` graph
(`G.IsSTGraph s t`: `s` is the unique source and `t` the unique sink of `G`, every vertex is
reachable from `s`, and every vertex reaches `t`), and let `u, v` be vertices. Then `u` is an
entry of the `s`-dominator tree path `G.sDomTreePath s v` if and only if `u` `s`-dominates `v`.

Source: F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via
Dominators", arXiv:2511.19153 (2025), Section 2. -/
theorem IsSTGraph.mem_sDomTreePath_iff (hG : G.IsSTGraph s t) (u v : V) :
    u ∈ G.sDomTreePath s v ↔ G.SDominates s u v := by
  classical
  obtain ⟨p, hp⟩ := reaches_exists_path (hG.reaches_from_source v)
  rw [sDomTreePath_eq_filter hG hp, List.mem_filter, decide_eq_true_iff]
  exact ⟨fun h => h.2, fun h => ⟨h p hp, h⟩⟩

/-- **Ancestors in the `t`-dominator tree are the `t`-dominators.** Let `G` be an `s`-`t` graph
(`G.IsSTGraph s t`: `s` is the unique source and `t` the unique sink of `G`, every vertex is
reachable from `s`, and every vertex reaches `t`), and let `u, v` be vertices. Then `u` is an
entry of the `t`-dominator tree path `G.tDomTreePath t v` if and only if `u` `t`-dominates `v`.

Source: F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via
Dominators", arXiv:2511.19153 (2025), Section 2. -/
theorem IsSTGraph.mem_tDomTreePath_iff (hG : G.IsSTGraph s t) (u v : V) :
    u ∈ G.tDomTreePath t v ↔ G.TDominates t u v := by
  classical
  obtain ⟨q, hq⟩ := reaches_exists_path (hG.reaches_to_sink v)
  rw [tDomTreePath_eq_filter hG hq, List.mem_filter, decide_eq_true_iff]
  exact ⟨fun h => h.2, fun h => ⟨h q hq, h⟩⟩

end Dominators

/-! ### Safe sequences -/

section Safety

variable {s t v : V}

/-- **Existence of walk covers.** Let `G` be an `s`-`t` graph (`G.IsSTGraph s t`: `s` is the
unique source and `t` the unique sink of `G`, every vertex is reachable from `s`, and every
vertex reaches `t`), and let `C : Set V` be a set of vertices. Then `G` has a `C`-walk cover.

Source: F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via
Dominators", arXiv:2511.19153 (2025), Section 2 (walk covers). -/
theorem IsSTGraph.exists_isWalkCover (hG : G.IsSTGraph s t) (C : Set V) :
    ∃ P, G.IsWalkCover s t C P := by
  refine ⟨{w | G.IsWalkBetween s t w}, fun w hw => hw, fun c _ => ?_⟩
  obtain ⟨ws, hws⟩ := reflTransGen_iff_exists_isWalkBetween.1 (hG.reaches_from_source c)
  obtain ⟨wt, hwt⟩ := reflTransGen_iff_exists_isWalkBetween.1 (hG.reaches_to_sink c)
  exact ⟨ws ++ wt.tail, walk_append hws hwt, List.mem_append_left _ (walk_last_mem hws)⟩

/-- **Walks through a vertex contain its extension.** Let `G` be an `s`-`t` graph
(`G.IsSTGraph s t`: `s` is the unique source and `t` the unique sink of `G`, every vertex is
reachable from `s`, and every vertex reaches `t`), let `w` be a walk of `G` from `s` to `t`, and
let `v` be an entry of `w`. Then `G.extension s t v <+ w`.

Source: F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via
Dominators", arXiv:2511.19153 (2025), Appendix B, proof of Theorem 4. -/
theorem IsSTGraph.extension_sublist (hG : G.IsSTGraph s t) {w : List V}
    (hw : G.IsWalkBetween s t w) (hv : v ∈ w) : G.extension s t v <+ w := by
  classical
  obtain ⟨w₁, w₂, rfl, h₁, h₂⟩ := walk_split hw hv
  obtain ⟨p, hp, hps⟩ := IsWalkBetween.exists_isPathBetween_sublist h₁
  obtain ⟨q, hq, hqs⟩ := IsWalkBetween.exists_isPathBetween_sublist h₂
  obtain ⟨q', rfl⟩ := List.head?_eq_some_iff.1 hq.1.2.1
  have hT : (G.tDomTreePath t v).tail = q'.filter fun x => decide (G.TDominates t x v) := by
    rw [tDomTreePath_eq_filter hG hq, List.filter_cons_of_pos (by simpa using tDom_refl t v)]
    rfl
  rw [extension, sDomTreePath_eq_filter hG hp, hT,
    show w₁ ++ v :: w₂ = (w₁ ++ [v]) ++ w₂ by simp]
  exact (List.filter_sublist.trans hps).append
    (List.filter_sublist.trans (List.cons_sublist_cons.1 hqs))

private theorem exists_path_not_sublist (hs : ∀ x, Relation.ReflTransGen G.Adj s x) {L Y : List V}
    (hL : G.IsSDomTreePath s v L) (hY : ¬ Y <+ L) :
    ∃ p, G.IsPathBetween s v p ∧ ¬ Y <+ p := by
  classical
  by_cases hall : ∀ y ∈ Y, G.SDominates s y v
  · obtain ⟨p, hp⟩ := reaches_exists_path (hs v)
    refine ⟨p, hp, fun hYp => hY ?_⟩
    rw [sTreePath_eq_filter hs hp hL]
    have := hYp.filter fun x => decide (G.SDominates s x v)
    rwa [List.filter_eq_self.2 (by simpa using hall)] at this
  · obtain ⟨y, hy⟩ := not_forall.1 hall
    obtain ⟨hyY, hny⟩ := not_imp.1 hy
    unfold SDominates at hny
    obtain ⟨p, hp⟩ := not_forall.1 hny
    obtain ⟨hp, hyp⟩ := not_imp.1 hp
    exact ⟨p, hp, fun hYp => hyp (hYp.subset hyY)⟩

private theorem exists_path_not_sublist_dropLast (hs : ∀ x, Relation.ReflTransGen G.Adj s x)
    {L Y : List V}
    (hL : G.IsSDomTreePath s v L) (hY : ¬ Y <+ L.dropLast) :
    ∃ p, G.IsPathBetween s v p ∧ ¬ Y <+ p.dropLast := by
  classical
  by_cases hall : ∀ y ∈ Y, G.SDominates s y v
  · obtain ⟨p, hp⟩ := reaches_exists_path (hs v)
    refine ⟨p, hp, fun hYp => hY ?_⟩
    have hL' := sTreePath_eq_filter hs hp hL
    obtain ⟨p', rfl⟩ := List.getLast?_eq_some_iff.1 hp.1.2.2
    rw [hL', List.filter_append, List.filter_cons_of_pos (by simpa using sDom_refl s v),
      List.filter_nil, List.dropLast_concat]
    rw [List.dropLast_concat] at hYp
    have := hYp.filter fun x => decide (G.SDominates s x v)
    rwa [List.filter_eq_self.2 (by simpa using hall)] at this
  · obtain ⟨y, hy⟩ := not_forall.1 hall
    obtain ⟨hyY, hny⟩ := not_imp.1 hy
    unfold SDominates at hny
    obtain ⟨p, hp⟩ := not_forall.1 hny
    obtain ⟨hp, hyp⟩ := not_imp.1 hp
    exact ⟨p, hp, fun hYp => hyp ((hYp.trans (List.dropLast_sublist p)).subset hyY)⟩

private theorem exists_tpath_not_sublist_tail (ht : ∀ x, Relation.ReflTransGen G.Adj x t)
    {L Z : List V}
    (hL : G.IsTDomTreePath t v L) (hZ : ¬ Z <+ L.tail) :
    ∃ q, G.IsPathBetween v t q ∧ ¬ Z <+ q.tail := by
  have hZ' : ¬ Z.reverse <+ L.reverse.dropLast := by
    rw [List.dropLast_reverse, List.reverse_sublist]
    exact hZ
  obtain ⟨p, hp, hnp⟩ := exists_path_not_sublist_dropLast (G := G.reverse)
    (fun x => rev_reaches.2 (ht x)) (rev_treePath.2 hL) hZ'
  refine ⟨p.reverse, rev_path.1 hp, fun h => hnp ?_⟩
  rw [List.tail_reverse] at h
  simpa using List.reverse_sublist.2 h

/- A list that is no subsequence of the extension of `v` is avoided by a walk through `v`. -/
private theorem exists_walk_not_sublist (hG : G.IsSTGraph s t) {X : List V}
    (hX : ¬ X <+ G.extension s t v) :
    ∃ w, G.IsWalkBetween s t w ∧ v ∈ w ∧ ¬ X <+ w := by
  classical
  have hS := sDomTreePath_spec hG.reaches_from_source v
  have hT := tDomTreePath_spec hG.reaches_to_sink v
  have hext : G.extension s t v = G.sDomTreePath s v ++ (G.tDomTreePath t v).tail := rfl
  have hex₁ : ∃ i, ¬ X.take i <+ G.sDomTreePath s v := ⟨X.length, by
    rw [List.take_length]
    exact fun h => hX (hext ▸ h.trans (List.sublist_append_left _ _))⟩
  have hi₀ := Nat.find_spec hex₁
  have hlt : ∀ i < Nat.find hex₁, X.take i <+ G.sDomTreePath s v :=
    fun i hi => not_not.1 (Nat.find_min hex₁ hi)
  have hex₂ : ∃ j, X.drop j <+ (G.tDomTreePath t v).tail := ⟨X.length, by simp⟩
  have hj₀ := Nat.find_spec hex₂
  have hpos : 0 < Nat.find hex₂ := by
    rcases Nat.eq_zero_or_pos (Nat.find hex₂) with h | h
    · rw [h, List.drop_zero] at hj₀
      exact absurd (hext ▸ hj₀.trans (List.sublist_append_right _ _)) hX
    · exact h
  have hj₁ : ¬ X.drop (Nat.find hex₂ - 1) <+ (G.tDomTreePath t v).tail :=
    Nat.find_min hex₂ (by omega)
  obtain ⟨p, hp, hnp⟩ := exists_path_not_sublist hG.reaches_from_source hS hi₀
  obtain ⟨q, hq, hnq⟩ := exists_tpath_not_sublist_tail hG.reaches_to_sink hT hj₁
  refine ⟨p ++ q.tail, walk_append hp.1 hq.1, List.mem_append_left _ (walk_last_mem hp.1), ?_⟩
  intro hXw
  obtain ⟨X₁, X₂, hX12, h₁, h₂⟩ := List.sublist_append_iff.1 hXw
  have htake : X.take X₁.length = X₁ := by rw [hX12]; exact List.take_left
  have hdrop : X.drop X₁.length = X₂ := by rw [hX12]; exact List.drop_left
  have ha₁ : X₁.length < Nat.find hex₁ := by
    by_contra hge
    refine hnp ((List.take_sublist_take_left (l := X)
      (by omega : Nat.find hex₁ ≤ X₁.length)).trans ?_)
    rw [htake]
    exact h₁
  have ha₂ : Nat.find hex₂ ≤ X₁.length := by
    by_contra hlt'
    refine hnq ((List.drop_sublist_drop_left X (by omega : X₁.length ≤ Nat.find hex₂ - 1)).trans ?_)
    rw [hdrop]
    exact h₂
  apply hX
  rw [hext, ← List.take_append_drop X₁.length X]
  exact (hlt _ ha₁).append ((List.drop_sublist_drop_left X ha₂).trans hj₀)

/-- **Dominator characterization of safe sequences for walk covers.** Let `G` be an `s`-`t`
graph (`G.IsSTGraph s t`: `s` is the unique source and `t` the unique sink of `G`, every vertex
is reachable from `s`, and every vertex reaches `t`), let `C : Set V` be a set of vertices, and
let `X` be a list of vertices. Then `X` is a `C`-safe sequence (`G.IsSafe s t C X`) if and only
if `X <+ G.extension s t v` for some vertex `v ∈ C`.

Source: F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via
Dominators", arXiv:2511.19153 (2025), Section 3, Theorem 4. -/
theorem IsSTGraph.isSafe_iff (hG : G.IsSTGraph s t) (C : Set V) (X : List V) :
    G.IsSafe s t C X ↔ ∃ v ∈ C, X <+ G.extension s t v := by
  constructor
  · rintro ⟨-, hsafe⟩
    by_contra hcon
    have hcov : G.IsWalkCover s t C {w | G.IsWalkBetween s t w ∧ ¬ X <+ w} := by
      refine ⟨fun w hw => hw.1, fun c hc => ?_⟩
      obtain ⟨w, hw, hcw, hXw⟩ := exists_walk_not_sublist hG fun h => hcon ⟨c, hc, h⟩
      exact ⟨w, ⟨hw, hXw⟩, hcw⟩
    obtain ⟨w, hw, hXw⟩ := hsafe _ hcov
    exact hw.2 hXw
  · rintro ⟨v, hv, hX⟩
    refine ⟨?_, fun P hP => ?_⟩
    · obtain ⟨ws, hws⟩ := reflTransGen_iff_exists_isWalkBetween.1 (hG.reaches_from_source v)
      obtain ⟨wt, hwt⟩ := reflTransGen_iff_exists_isWalkBetween.1 (hG.reaches_to_sink v)
      have hW := walk_append hws hwt
      have hvW : v ∈ ws ++ wt.tail := List.mem_append_left _ (walk_last_mem hws)
      have hpw := (walk_pairwise_reaches hW).sublist (hX.trans (hG.extension_sublist hW hvW))
      exact (hpw.imp fun h => reaches_exists_path h).isChain
    · obtain ⟨w, hwP, hvw⟩ := hP.2 v hv
      exact ⟨w, hwP, hX.trans (hG.extension_sublist (hP.1 w hwP) hvw)⟩

/-- **Safe sequences for covers of all vertices.** Let `G` be an `s`-`t` graph
(`G.IsSTGraph s t`: `s` is the unique source and `t` the unique sink of `G`, every vertex is
reachable from `s`, and every vertex reaches `t`), and let `X` be a list of vertices. Then `X` is
safe for walk covers of all vertices (`G.IsSafe s t Set.univ X`) if and only if
`X <+ G.extension s t v` for some vertex `v`.

Source: F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via
Dominators", arXiv:2511.19153 (2025), Section 3, Theorem 1. -/
theorem IsSTGraph.isSafe_univ_iff (hG : G.IsSTGraph s t) (X : List V) :
    G.IsSafe s t Set.univ X ↔ ∃ v, X <+ G.extension s t v := by
  simp [hG.isSafe_iff]

end Safety

/-! ### Dominator trees and ancestors -/

section Ancestors

variable {s t u v w : V}

/-- **Parent of the sink in the `t`-dominator tree.** For every digraph `G` and vertex `t`,
`G.tParent t t = t`.

Source: F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via
Dominators", arXiv:2511.19153 (2025), Section 2. -/
theorem tParent_self (t : V) : G.tParent t t = t := by
  unfold tParent
  split_ifs with h
  · exact absurd h.choose_spec (no_immT_sink _)
  · rfl

/-- **The parent map of the `t`-dominator tree.** Let `G` be an `s`-`t` graph
(`G.IsSTGraph s t`: `s` is the unique source and `t` the unique sink of `G`, every vertex is
reachable from `s`, and every vertex reaches `t`), and let `u ≠ t` be a vertex. Then
`G.tParent t u` is the immediate `t`-dominator of `u`, and it is the only vertex `w` with
`G.IsImmTDominator t w u`.

Source: F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via
Dominators", arXiv:2511.19153 (2025), Section 2. -/
theorem IsSTGraph.isImmTDominator_tParent_iff (hG : G.IsSTGraph s t) (hu : u ≠ t) (w : V) :
    G.IsImmTDominator t w u ↔ w = G.tParent t u := by
  have hex : ∃ w, G.IsImmTDominator t w u := by
    obtain ⟨L, hL⟩ := tTreePath_exists hG.reaches_to_sink u
    obtain ⟨L', rfl⟩ := List.head?_eq_some_iff.1 hL.1
    cases L' with
    | nil => exact absurd (by simpa using hL.2.1) hu
    | cons w L' => exact ⟨w, (List.isChain_cons_cons.1 hL.2.2).1⟩
  have hspec : G.IsImmTDominator t (G.tParent t u) u := by
    unfold tParent
    split
    next h => exact h.choose_spec
    next h => exact absurd hex h
  exact ⟨fun h => immT_unique hG.reaches_to_sink h hspec, fun h => h ▸ hspec⟩

private theorem tDom_tParent (hG : G.IsSTGraph s t) (u : V) :
    G.TDominates t (G.tParent t u) u := by
  by_cases hu : u = t
  · rw [hu, tParent_self]
    exact tDom_refl t t
  · exact ((hG.isImmTDominator_tParent_iff hu _).2 rfl).2.1

private theorem tDom_tParent_mono (hG : G.IsSTGraph s t) {a b : V}
    (h : G.TDominates t a b) : G.TDominates t (G.tParent t a) (G.tParent t b) := by
  by_cases hb : b = t
  · rw [hb] at h ⊢
    have ha : a = t := by simpa using h [t] (path_singleton t)
    rw [ha, tParent_self]
    exact tDom_refl t t
  by_cases hab : a = b
  · rw [hab]
    exact tDom_refl t _
  exact tDom_trans (tDom_tParent hG a)
    (((hG.isImmTDominator_tParent_iff hb _).2 rfl).2.2 a hab h)

private theorem tDom_domT_mono (hG : G.IsSTGraph s t) {a b : V} (h : G.TDominates t a b)
    (j : ℕ) : G.TDominates t (G.domT t a j) (G.domT t b j) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    simp only [domT, Function.iterate_succ_apply'] at ih ⊢
    exact tDom_tParent_mono hG ih

private theorem domT_succ (t u : V) (k : ℕ) :
    G.domT t u (k + 1) = G.domT t (G.tParent t u) k := by
  simp only [domT, Function.iterate_succ_apply]

/- If `u` is the immediate `s`-dominator of `w`, the `t`-parent of `u` `t`-dominates `w`. -/
private theorem tDom_tParent_of_immS (hG : G.IsSTGraph s t) (h : G.IsImmSDominator s u w) :
    G.TDominates t (G.tParent t u) w := by
  by_cases hu : u = t
  · rw [hu, tParent_self]
    exact tDom_sink t w
  have hxu : G.IsImmTDominator t (G.tParent t u) u := (hG.isImmTDominator_tParent_iff hu _).2 rfl
  by_contra hnot
  unfold TDominates at hnot
  obtain ⟨P, hP⟩ := not_forall.1 hnot
  obtain ⟨hP, hxP⟩ := not_imp.1 hP
  have hQ : ∀ Q, G.IsWalkBetween u w Q → G.tParent t u ∈ Q := by
    intro Q hQ
    obtain ⟨R, hR, hRs⟩ := IsWalkBetween.exists_isPathBetween_sublist (walk_append hQ hP.1)
    rcases List.mem_append.1 (hRs.subset (hxu.2.1 R hR)) with h' | h'
    · exact h'
    · exact absurd (List.mem_of_mem_tail h') hxP
  have hxw : G.SDominates s (G.tParent t u) w := by
    intro S hS
    obtain ⟨S₁, S₂, rfl, -, hS₂⟩ := path_split hS (h.2.1 S hS)
    exact (suffix_sub S₁ S₂ u).subset (hQ _ hS₂.1)
  have hxw' : G.tParent t u ≠ w := fun e => hxP (e ▸ walk_head_mem hP.1)
  have hxu' : G.SDominates s (G.tParent t u) u := h.2.2 _ hxw' hxw
  obtain ⟨S, hS⟩ := reaches_exists_path (hG.reaches_from_source w)
  obtain ⟨S₁, S₂, rfl, hS₁, hS₂⟩ := path_split hS (h.2.1 S hS)
  have h₁ : G.tParent t u ∈ S₁ := by simpa [hxu.1] using hxu' _ hS₁
  exact nodup_append_mem hS.2 h₁ (hQ _ hS₂.1)

private theorem sDom_of_isSDomAncestor {k : ℕ} (h : G.IsSDomAncestor s k u v) :
    G.SDominates s u v := by
  induction k generalizing u with
  | zero =>
    simp only [IsSDomAncestor] at h
    rw [h]
    exact sDom_refl s v
  | succ k ih =>
    simp only [IsSDomAncestor] at h
    obtain ⟨w, hw, hk⟩ := h
    exact sDom_trans hw.2.1 (ih hk)

private theorem tDom_domT_of_ancestor (hG : G.IsSTGraph s t) {k : ℕ}
    (h : G.IsSDomAncestor s k u v) : G.TDominates t (G.domT t u k) v := by
  induction k generalizing u with
  | zero =>
    simp only [IsSDomAncestor] at h
    rw [h]
    exact tDom_refl t v
  | succ k ih =>
    simp only [IsSDomAncestor] at h
    obtain ⟨w, hw, hk⟩ := h
    rw [domT_succ]
    exact tDom_trans (tDom_domT_mono hG (tDom_tParent_of_immS hG hw) k) (ih hk)

private theorem eq_domT_of_ancestor (hG : G.IsSTGraph s t) {k : ℕ}
    (h : G.IsSDomAncestor s k u v) (hvu : G.TDominates t v u) : v = G.domT t u k := by
  induction k generalizing u with
  | zero =>
    simp only [IsSDomAncestor] at h
    rw [h]
    rfl
  | succ k ih =>
    simp only [IsSDomAncestor] at h
    obtain ⟨w, hw, hk⟩ := h
    have hwv : G.SDominates s w v := sDom_of_isSDomAncestor hk
    by_cases hut : u = t
    · rw [hut] at hvu ⊢
      have hv : v = t := by simpa using hvu [t] (path_singleton t)
      rw [hv, domT, Function.iterate_fixed (tParent_self t)]
    have hvw : G.TDominates t v w := by
      intro P hP
      by_cases hwv' : w = v
      · rw [← hwv']
        exact walk_head_mem hP.1
      obtain ⟨S, hS⟩ := reaches_exists_path (hG.reaches_from_source w)
      obtain ⟨S₁, S₂, rfl, -, hS₂⟩ := path_split hS (hw.2.1 S hS)
      obtain ⟨R, hR, hRs⟩ := IsWalkBetween.exists_isPathBetween_sublist (walk_append hS₂.1 hP.1)
      rcases List.mem_append.1 (hRs.subset (hvu R hR)) with h' | h'
      · exact absurd ((suffix_sub S₁ S₂ u).subset h') (not_mem_of_sDom hwv hwv' hS)
      · exact List.mem_of_mem_tail h'
    have hwu : G.TDominates t w u := by
      intro P hP
      by_cases hwv' : w = v
      · rw [hwv']
        exact hvu P hP
      obtain ⟨P₁, P₂, rfl, hP₁, -⟩ := path_split hP (hvu P hP)
      obtain ⟨Q, hQ⟩ := reaches_exists_path (hG.reaches_from_source u)
      obtain ⟨R, hR, hRs⟩ := IsWalkBetween.exists_isPathBetween_sublist (walk_append hQ.1 hP₁.1)
      rcases List.mem_append.1 (hRs.subset (hwv R hR)) with h' | h'
      · exact absurd h' (not_mem_of_sDom hw.2.1 hw.1 hQ)
      · exact (prefix_sub P₁ P₂ v).subset (List.mem_of_mem_tail h')
    have hwp : w = G.tParent t u :=
      tDom_antisymm (hG.reaches_to_sink _)
        (((hG.isImmTDominator_tParent_iff hut _).2 rfl).2.2 w hw.1.symm hwu)
        (tDom_tParent_of_immS hG hw)
    rw [domT_succ, ← hwp]
    exact ih hk hvw

/-- **`s`-dominator ancestors and `t`-domination.** Let `G` be an `s`-`t` graph
(`G.IsSTGraph s t`: `s` is the unique source and `t` the unique sink of `G`, every vertex is
reachable from `s`, and every vertex reaches `t`), let `k` be a natural number, and let `u, v` be
vertices such that `u` is the `k`-th ancestor of `v` in the `s`-dominator tree
(`G.IsSDomAncestor s k u v`). Then the `k`-th iterated `t`-dominator tree parent
`G.domT t u k` of `u` `t`-dominates `v`, and if `v` `t`-dominates `u`, then
`v = G.domT t u k`.

Source: F. Sena and A. I. Tomescu, "Fast and Flexible Flow Decompositions in General Graphs via
Dominators", arXiv:2511.19153 (2025), Section 3, Lemma 1. -/
theorem IsSTGraph.tDominates_domT_of_isSDomAncestor (hG : G.IsSTGraph s t) {k : ℕ} {u v : V}
    (h : G.IsSDomAncestor s k u v) :
    G.TDominates t (G.domT t u k) v ∧ (G.TDominates t v u → v = G.domT t u k) :=
  ⟨tDom_domT_of_ancestor hG h, eq_domT_of_ancestor hG h⟩

end Ancestors

end Digraph
