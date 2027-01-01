/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.RadixTrie
public import Mathlib.Order.Defs.LinearOrder
import Mathlib.Data.List.Sort

/-!
# Radix tries with ordered children

A valid radix trie is path-compressed, but it may store the child edges of a node in any order.
`Ordered` asks for them in increasing order of the first symbols of their labels. Over a linearly
ordered alphabet, a valid trie with ordered children is then determined by its entries
(`Valid.eq_of_mem_entries_iff`): the label of a root edge is the longest common prefix of the keys
that start with its first symbol, so tries with the same entries have the same root edges.
-/

@[expose] public section

universe u v

namespace Cslib.Algorithms.Lean

namespace RadixTrie

/-- **Radix trie with ordered children.** For an alphabet with a relation $<$, a radix trie has
ordered children when, at each of its nodes, the first symbol of the label of a child edge is
smaller than the first symbol of the label of every child edge stored after it. An edge with an
empty label, which a valid trie does not have, sets no condition. -/
inductive Ordered {α : Type u} {β : Type v} [LT α] : RadixTrie α β → Prop where
  | node {value : Option β} {children : List (List α × RadixTrie α β)}
      (heads : children.Pairwise fun e f => ∀ a ∈ e.1.head?, ∀ b ∈ f.1.head?, a < b)
      (sub : ∀ e ∈ children, Ordered e.2) : Ordered (.node value children)

-- In two valid tries with the same entries, the labels of two root edges that start with the same
-- symbol are equal: one is a prefix of the other.
private theorem label_isPrefix {α : Type u} {β : Type v} {v v' : Option β}
    {es es' : List (List α × RadixTrie α β)} (ht : (RadixTrie.node v es).Valid)
    (hu : (RadixTrie.node v' es').Valid)
    (h : ∀ k b, (k, b) ∈ (RadixTrie.node v es).entries ↔ (k, b) ∈ (RadixTrie.node v' es').entries)
    {e f : List α × RadixTrie α β} (he : e ∈ es) (hf : f ∈ es') (hef : e.1.head? = f.1.head?) :
    f.1 <+: e.1 := by
  have hne' := hu.nodup_child_heads
  obtain ⟨ne, -, hv, hc⟩ := ht
  obtain ⟨ne', -, -, -⟩ := hu
  -- Every key below `e` continues the label of `f`.
  have key : ∀ k b, (k, b) ∈ e.2.entries → f.1 <+: e.1 ++ k := by
    intro k b hk
    have h1 := (h (e.1 ++ k) b).mp (mem_entries_node_iff.mpr (.inr ⟨e.1, e.2, k, he, hk, rfl⟩))
    rcases mem_entries_node_iff.mp h1 with ⟨h2, -⟩ | ⟨l, c, k', hg, -, h2⟩
    · exact absurd (List.append_eq_nil_iff.mp h2).1 (ne e he)
    · have h3 := congrArg List.head? h2
      rw [List.head?_append_of_ne_nil _ (ne e he), List.head?_append_of_ne_nil l (ne' _ hg),
        hef] at h3
      obtain rfl := List.inj_on_of_nodup_map hne' hf hg h3
      exact ⟨k', h2.symm⟩
  by_contra hnot
  obtain ⟨k₀, b₀, h₀⟩ := (hv e he).exists_mem_entries (hc e he)
  obtain ⟨r, hr⟩ := (List.prefix_or_prefix_of_prefix (key k₀ b₀ h₀)
    (List.prefix_append e.1 k₀)).resolve_left hnot
  have key' : ∀ k b, (k, b) ∈ e.2.entries → r <+: k := by
    intro k b hk
    have := key k b hk
    rwa [← hr, List.prefix_append_right_inj] at this
  obtain ⟨c, r, rfl⟩ := List.exists_cons_of_ne_nil (l := r) (by
    rintro rfl
    exact hnot (by rw [← hr, List.append_nil]; exact List.prefix_rfl))
  obtain ⟨l, w, gs⟩ := e
  have hve := hv _ he
  have hce : w ≠ none ∨ 2 ≤ gs.length := hc _ he
  rcases hce with hw | hw
  · obtain ⟨b, rfl⟩ := Option.ne_none_iff_exists'.mp hw
    simpa using key' [] b (mem_entries_node_iff.mpr (.inl ⟨rfl, rfl⟩))
  · match gs, hw with
    | g₁ :: g₂ :: gs, _ =>
      have hheads := hve.nodup_child_heads
      obtain ⟨neg, -, hvg, hcg⟩ := hve
      have head : ∀ g ∈ g₁ :: g₂ :: gs, g.1.head? = some c := by
        intro g hg
        obtain ⟨k, b, hk⟩ := (hvg g hg).exists_mem_entries (hcg g hg)
        obtain ⟨s, hs⟩ := key' (g.1 ++ k) b
          (mem_entries_node_iff.mpr (.inr ⟨g.1, g.2, k, hg, hk, rfl⟩))
        rw [← List.head?_append_of_ne_nil g.1 (neg g hg) (l₂ := k), ← hs]
        rfl
      simp [head g₁ (by simp), head g₂ (by simp)] at hheads

-- In two valid tries with the same entries, every root edge of the first has a root edge of the
-- second with the same label and the same entries below it.
private theorem exists_child_of_mem {α : Type u} {β : Type v} {v v' : Option β}
    {es es' : List (List α × RadixTrie α β)} (ht : (RadixTrie.node v es).Valid)
    (hu : (RadixTrie.node v' es').Valid)
    (h : ∀ k b, (k, b) ∈ (RadixTrie.node v es).entries ↔ (k, b) ∈ (RadixTrie.node v' es').entries)
    {e : List α × RadixTrie α β} (he : e ∈ es) :
    ∃ f ∈ es', f.1 = e.1 ∧ ∀ k b, (k, b) ∈ e.2.entries ↔ (k, b) ∈ f.2.entries := by
  have ht' := ht
  have hu' := hu
  obtain ⟨ne, -, hv, hc⟩ := ht
  obtain ⟨ne', -, -, -⟩ := hu
  obtain ⟨k₀, b₀, h₀⟩ := (hv e he).exists_mem_entries (hc e he)
  have h1 := (h (e.1 ++ k₀) b₀).mp (mem_entries_node_iff.mpr (.inr ⟨e.1, e.2, k₀, he, h₀, rfl⟩))
  rcases mem_entries_node_iff.mp h1 with ⟨h2, -⟩ | ⟨l, c, k', hf, -, h2⟩
  · exact absurd (List.append_eq_nil_iff.mp h2).1 (ne e he)
  · have h3 := congrArg List.head? h2
    rw [List.head?_append_of_ne_nil _ (ne e he), List.head?_append_of_ne_nil l (ne' _ hf)] at h3
    have h4 : l = e.1 := by
      have p1 := label_isPrefix ht' hu' h he hf h3
      have p2 := label_isPrefix hu' ht' (fun k b => (h k b).symm) hf he h3.symm
      exact p1.eq_of_length_le p2.length_le
    refine ⟨(l, c), hf, h4, fun k b => ?_⟩
    rw [← ht'.mem_entries_node_append_iff he, ← hu'.mem_entries_node_append_iff hf, ← h4]
    exact h _ _

/-- **A valid radix trie with ordered children is determined by its entries.** Let $t$ and $u$ be
radix tries whose keys are lists over a linearly ordered alphabet. Suppose that both are valid and
have ordered children, and that every pair of a key and a value is an entry of $t$ if and only if it
is an entry of $u$. Then $t = u$. -/
theorem Valid.eq_of_mem_entries_iff {α : Type u} {β : Type v} [LinearOrder α]
    {t u : RadixTrie α β} (ht : t.Valid) (hu : u.Valid) (ot : t.Ordered) (ou : u.Ordered)
    (h : ∀ k b, (k, b) ∈ t.entries ↔ (k, b) ∈ u.entries) : t = u := by
  induction ht generalizing u with
  | @node v es ne hd hv hc ih =>
    obtain ⟨v', es'⟩ := u
    have ht : (RadixTrie.node v es).Valid := .node ne hd hv hc
    have hu' := hu
    obtain ⟨ne', -, hv', hc'⟩ := hu
    obtain ⟨op, os⟩ := ot
    obtain ⟨op', os'⟩ := ou
    have hvv : v = v' := by
      ext b
      have h1 := h [] b
      have no : ∀ {w : Option β} {gs : List (List α × RadixTrie α β)}, (∀ g ∈ gs, g.1 ≠ []) →
          (([], b) ∈ (RadixTrie.node w gs).entries ↔ w = some b) := by
        intro w gs hgs
        rw [mem_entries_node_iff]
        constructor
        · rintro (⟨-, h⟩ | ⟨l, c, k, hg, -, h⟩)
          · exact h
          · exact absurd (List.append_eq_nil_iff.mp h.symm).1 (hgs _ hg)
        · exact fun h => .inl ⟨rfl, h⟩
      rw [no ne, no ne'] at h1
      exact h1
    have hmem : ∀ e, e ∈ es ↔ e ∈ es' := by
      intro e
      constructor
      · intro he
        obtain ⟨f, hf, h1, h2⟩ := exists_child_of_mem ht hu' h he
        have := ih e he (hv' f hf) (os e he) (os' f hf) h2
        rwa [Prod.ext h1.symm this]
      · intro hf
        obtain ⟨e', he, h1, h2⟩ := exists_child_of_mem hu' ht (fun k b => (h k b).symm) hf
        have := ih e' he (hv' e hf) (os e' he) (os' e hf) fun k b => (h2 k b).symm
        rwa [← Prod.ext h1 this]
    -- Both lists of edges are strictly ordered by the first symbols of their labels.
    let r : List α × RadixTrie α β → List α × RadixTrie α β → Prop := fun e f =>
      ∃ a b, e.1.head? = some a ∧ f.1.head? = some b ∧ a < b
    have hr : ∀ {gs : List (List α × RadixTrie α β)}, (∀ g ∈ gs, g.1 ≠ []) →
        (gs.Pairwise fun e f => ∀ a ∈ e.1.head?, ∀ b ∈ f.1.head?, a < b) → gs.Pairwise r := by
      intro gs hgs hp
      refine hp.imp_of_mem fun {e f} he hf hef => ?_
      obtain ⟨a, x, hx⟩ := List.exists_cons_of_ne_nil (hgs e he)
      obtain ⟨b, y, hy⟩ := List.exists_cons_of_ne_nil (hgs f hf)
      have ha : e.1.head? = some a := by rw [hx]; rfl
      have hb : f.1.head? = some b := by rw [hy]; rfl
      exact ⟨a, b, ha, hb, hef a ha b hb⟩
    have irrefl : Std.Irrefl r := ⟨fun e ⟨a, b, ha, hb, hab⟩ => by
      rw [ha] at hb
      exact hab.ne (Option.some.inj hb)⟩
    have antisymm : Std.Antisymm r := ⟨fun e f ⟨a, b, ha, hb, hab⟩ ⟨c, d, hc, hd, hcd⟩ => by
      rw [hb] at hc
      rw [ha] at hd
      obtain rfl := Option.some.inj hc
      obtain rfl := Option.some.inj hd
      exact absurd hab hcd.not_gt⟩
    rw [hvv, List.Pairwise.eq_of_mem_iff (hr ne op) (hr ne' op') fun e => hmem e]

end RadixTrie

end Cslib.Algorithms.Lean
