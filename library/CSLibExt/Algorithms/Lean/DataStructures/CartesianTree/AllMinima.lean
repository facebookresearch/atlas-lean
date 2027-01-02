/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.CartesianTree

/-!
# Cartesian trees whose nodes hold all minima

The Cartesian tree `build xs` splits a list at the first occurrence of its minimum, so equal minima
of a range end up in several nodes. Here a node takes all occurrences of the minimum of its range at
once: a minimum that occurs `k` times cuts the range into `k + 1` parts, the ranges of the children
of the node. An empty range is a leaf, and the leaves hold given values in order.

`IsAllMinima xs bs t` says that `t` is this tree for the list `xs` with the leaves `bs`, and
`buildAllMinima xs bs` computes it from `build xs` by merging each node into its parent when it is a
right child with the same key. `isAllMinima_iff` shows that the two agree.
-/

@[expose] public section

universe u v

namespace Cslib.Algorithms.Lean.CartesianTree

/-- **Multiway tree.** For types $\alpha$ and $\beta$, a multiway tree is either a leaf holding an
element of $\beta$, or a node holding a key in $\alpha$ and a finite list of multiway trees, its
children in order. -/
inductive MultiwayTree (α : Type u) (β : Type v) : Type (max u v) where
  | leaf (value : β) : MultiwayTree α β
  | node (key : α) (children : List (MultiwayTree α β)) : MultiwayTree α β

variable {α : Type u} {β : Type v}

/-- **Cartesian tree with all minima.** Let $\alpha$ have a relation $<$, let $xs$ be a list over
$\alpha$ and $bs$ a list over $\beta$. The relation between $xs$, $bs$ and a multiway tree $t$ is
defined inductively. It holds in two cases.

- $xs$ is empty, $bs$ has one entry $b$, and $t$ is the leaf holding $b$.
- There are $m \in \alpha$ and $k \ge 2$ triples $(xs_i, bs_i, t_i)$, each in this relation, such
  that every entry of every $xs_i$ is larger than $m$, the list $xs$ is
  $xs_1, m, xs_2, m, \dots, m, xs_k$, the list $bs$ is $bs_1, bs_2, \dots, bs_k$, and $t$ is the
  node with key $m$ and children $t_1, \dots, t_k$.

For a linear order, $m$ is the minimum of $xs$ and the node holds all its $k - 1$ occurrences.

Source: E. Demaine, *6.851: Advanced Data Structures*, Lecture 16 "Strings" (scribe notes), MIT,
Section 4.2.2, for the Cartesian tree with all minima at the root (not read; unverified). -/
inductive IsAllMinima [LT α] : List α → List β → MultiwayTree α β → Prop where
  | leaf (b : β) : IsAllMinima [] [b] (.leaf b)
  | node (m : α) (parts : List (List α × List β × MultiwayTree α β)) (two : 2 ≤ parts.length)
      (lt : ∀ p ∈ parts, ∀ x ∈ p.1, m < x) (sub : ∀ p ∈ parts, IsAllMinima p.1 p.2.1 p.2.2) :
      IsAllMinima ([m].intercalate (parts.map fun p => p.1)) (parts.flatMap fun p => p.2.1)
        (.node m (parts.map fun p => p.2.2))

/-- **Children of a merged right subtree.** For a key $m$ of a type with decidable equality, a leaf
gives the list of itself, a node with key $m$ gives the list of its children, and a node with
another key gives the list of itself. -/
def absorb [DecidableEq α] (m : α) : MultiwayTree α β → List (MultiwayTree α β)
  | .leaf b => [.leaf b]
  | .node k children => if k = m then children else [.node k children]

/-- **Merging equal keys on right edges.** Let the keys have decidable equality and let $\beta$ have
a default element. For a binary tree and a list $bs$ over $\beta$, the empty tree becomes a leaf
holding the first entry of $bs$ (the default element when $bs$ is empty). A node with key $m$, a
left subtree with $\ell$ nodes and a right subtree becomes a node with key $m$: its first child
comes from the left subtree and the first $\ell + 1$ entries of $bs$, and its other children come
from the right subtree and the remaining entries of $bs$, which give one child, or the children of
the resulting node when its key is $m$. -/
def mergeMinima [DecidableEq α] [Inhabited β] : BinaryTree α → List β → MultiwayTree α β
  | .nil, bs => .leaf (bs.headD default)
  | .node m l r, bs => .node m (mergeMinima l (bs.take (l.numNodes + 1)) ::
      absorb m (mergeMinima r (bs.drop (l.numNodes + 1))))

/-- **Construction of the Cartesian tree with all minima.** For a list $xs$ over a linear order and
a list $bs$ over a type with a default element, merge equal keys on right edges in the Cartesian
tree of $xs$, with the entries of $bs$ as leaves. -/
def buildAllMinima [LinearOrder α] [Inhabited β] (xs : List α) (bs : List β) : MultiwayTree α β :=
  mergeMinima (build xs) bs

private theorem intercalate_parts (m : α) (p q : List α × List β × MultiwayTree α β)
    (parts : List (List α × List β × MultiwayTree α β)) :
    [m].intercalate ((p :: q :: parts).map fun p => p.1) =
      p.1 ++ m :: [m].intercalate ((q :: parts).map fun p => p.1) := by
  simp

private theorem length_flatMap_eq (m : α) : ∀ {parts : List (List α × List β × MultiwayTree α β)},
    parts ≠ [] → (∀ p ∈ parts, p.2.1.length = p.1.length + 1) →
      (parts.flatMap fun p => p.2.1).length =
        ([m].intercalate (parts.map fun p => p.1)).length + 1
  | [], h, _ => absurd rfl h
  | [p], _, h => by simp [h p (by simp)]
  | p :: q :: parts, _, h => by
      have ih := length_flatMap_eq m (parts := q :: parts) (by simp)
        (fun p hp => h p (List.mem_cons_of_mem _ hp))
      rw [List.flatMap_cons, List.length_append, ih, h p (by simp), intercalate_parts]
      simp only [List.length_append, List.length_cons]
      omega

-- A Cartesian tree with all minima has one leaf more than its list has entries.
theorem IsAllMinima.length_eq [LT α] {xs : List α} {bs : List β} {t : MultiwayTree α β}
    (h : IsAllMinima xs bs t) : bs.length = xs.length + 1 := by
  induction h with
  | leaf => rfl
  | node m parts two _ _ ih => exact length_flatMap_eq m (by rintro rfl; simp at two) ih

private theorem append_cons_inj {m : α} : ∀ {l l' r r' : List α}, m ∉ l → m ∉ l' →
    l ++ m :: r = l' ++ m :: r' → l = l' ∧ r = r'
  | [], [], _, _, _, _, h => ⟨rfl, List.tail_eq_of_cons_eq h⟩
  | [], y :: l', _, _, _, h', h => absurd (by simp [List.head_eq_of_cons_eq h]) h'
  | x :: l, [], _, _, h, _, h' => absurd (by simp [← List.head_eq_of_cons_eq h']) h
  | x :: l, y :: l', _, _, h, h', h'' => by
      obtain ⟨rfl, h1⟩ := List.cons.inj h''
      obtain ⟨rfl, rfl⟩ := append_cons_inj (fun h1 => h (List.mem_cons_of_mem _ h1))
        (fun h1 => h' (List.mem_cons_of_mem _ h1)) h1
      exact ⟨rfl, rfl⟩

variable [LinearOrder α]

private theorem mem_intercalate {m : α} : ∀ {parts : List (List α × List β × MultiwayTree α β)},
    (∀ p ∈ parts, ∀ x ∈ p.1, m < x) →
      (∀ x ∈ [m].intercalate (parts.map fun p => p.1), m ≤ x) ∧
        (2 ≤ parts.length → m ∈ [m].intercalate (parts.map fun p => p.1))
  | [], _ => by simp
  | [p], h => by
      simp only [List.map_cons, List.map_nil, List.intercalate_singleton]
      exact ⟨fun x hx => (h p (by simp) x hx).le, fun h => by simp at h⟩
  | p :: q :: parts, h => by
      have ih := (mem_intercalate (parts := q :: parts)
        (fun p hp => h p (List.mem_cons_of_mem _ hp))).1
      rw [intercalate_parts]
      refine ⟨fun x hx => ?_, fun _ => by simp⟩
      rw [List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · exact (h p (by simp) x hx).le
      · exact le_rfl
      · exact ih x hx

-- The parts of a list at its minima, and the leaves of each part, are determined.
private theorem parts_unique {m : α} :
    ∀ {ps qs : List (List α × List β × MultiwayTree α β)}, ps ≠ [] → qs ≠ [] →
      (∀ p ∈ ps, (∀ x ∈ p.1, m < x) ∧ p.2.1.length = p.1.length + 1 ∧
        ∀ t, IsAllMinima p.1 p.2.1 t → p.2.2 = t) →
      (∀ q ∈ qs, (∀ x ∈ q.1, m < x) ∧ q.2.1.length = q.1.length + 1 ∧
        IsAllMinima q.1 q.2.1 q.2.2) →
      [m].intercalate (ps.map fun p => p.1) = [m].intercalate (qs.map fun q => q.1) →
      (ps.flatMap fun p => p.2.1) = (qs.flatMap fun q => q.2.1) →
      (ps.map fun p => p.2.2) = qs.map fun q => q.2.2
  | [], _, h, _, _, _, _, _ => absurd rfl h
  | _ :: _, [], _, h, _, _, _, _ => absurd rfl h
  | [p], [q], _, _, hp, hq, h1, h2 => by
      simp only [List.map_cons, List.map_nil, List.intercalate_singleton, List.flatMap_cons,
        List.flatMap_nil, List.append_nil] at h1 h2 ⊢
      rw [(hp p (by simp)).2.2 q.2.2 (by rw [h1, h2]; exact (hq q (by simp)).2.2)]
  | [p], q :: q' :: qs, _, _, hp, _, h1, _ => by
      simp only [List.map_cons, List.map_nil, List.intercalate_singleton,
        List.intercalate_cons_cons] at h1
      exact absurd ((hp p (by simp)).1 m (by simp [h1])) (lt_irrefl m)
  | p :: p' :: ps, [q], _, _, _, hq, h1, _ => by
      simp only [List.map_cons, List.map_nil, List.intercalate_singleton,
        List.intercalate_cons_cons] at h1
      exact absurd ((hq q (by simp)).1 m (by simp [← h1])) (lt_irrefl m)
  | p :: p' :: ps, q :: q' :: qs, _, _, hp, hq, h1, h2 => by
      obtain ⟨p1, p2, p3⟩ := hp p (by simp)
      obtain ⟨q1, q2, q3⟩ := hq q (by simp)
      rw [intercalate_parts, intercalate_parts] at h1
      obtain ⟨e1, e2⟩ := append_cons_inj (fun h => lt_irrefl m (p1 m h))
        (fun h => lt_irrefl m (q1 m h)) h1
      obtain ⟨f1, f2⟩ := List.append_inj (show p.2.1 ++ (p' :: ps).flatMap (fun p => p.2.1) =
        q.2.1 ++ (q' :: qs).flatMap fun q => q.2.1 from h2) (by rw [p2, q2, e1])
      rw [List.map_cons, List.map_cons (f := fun q => q.2.2) (a := q),
        p3 q.2.2 (by rw [e1, f1]; exact q3),
        parts_unique (ps := p' :: ps) (qs := q' :: qs) (by simp) (by simp)
          (fun p hp' => hp p (List.mem_cons_of_mem _ hp'))
          (fun q hq' => hq q (List.mem_cons_of_mem _ hq')) e2 f2]

-- The list and the leaves determine the Cartesian tree with all minima.
theorem IsAllMinima.unique {xs : List α} {bs : List β} {t t' : MultiwayTree α β}
    (h : IsAllMinima xs bs t) (h' : IsAllMinima xs bs t') : t = t' := by
  induction h generalizing t' with
  | leaf b =>
    generalize hxs : ([] : List α) = xs at h'
    generalize hbs : [b] = bs at h'
    cases h' with
    | leaf b' => rw [List.singleton_inj.mp hbs]
    | node m parts two lt _ => simpa [← hxs] using (mem_intercalate lt).2 two
  | node m parts two lt sub ih =>
    have hm := mem_intercalate lt
    generalize hxs : [m].intercalate (parts.map fun p => p.1) = xs at h' hm
    generalize hbs : (parts.flatMap fun p => p.2.1) = bs at h'
    cases h' with
    | leaf b' => simpa using hm.2 two
    | node m' parts' two' lt' sub' =>
      have hm' := mem_intercalate lt'
      obtain rfl : m = m' := le_antisymm (hm.1 _ (hm'.2 two')) (hm'.1 _ (hm.2 two))
      rw [parts_unique (m := m) (by rintro rfl; simp at two) (by rintro rfl; simp at two')
        (fun p hp => ⟨lt p hp, (sub p hp).length_eq, fun _ => ih p hp⟩)
        (fun p hp => ⟨lt' p hp, (sub' p hp).length_eq, sub' p hp⟩) hxs hbs]

private theorem isAllMinima_mergeMinima_buildFuel [Inhabited β] : ∀ (n : ℕ) (xs : List α)
    (bs : List β), xs.length ≤ n → bs.length = xs.length + 1 →
      IsAllMinima xs bs (mergeMinima (buildFuel n xs) bs)
  | n, [], bs, _, hb => by
      obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hb
      cases n <;> exact .leaf b
  | n + 1, a :: as, bs, hn, hb => by
      obtain ⟨hEq, hl, hr⟩ := splitAtFirst_spec (listMin a as) (a :: as) (listMin_mem a as)
      have hnot := splitAtFirst_not_mem_fst (listMin a as) (a :: as) (listMin_mem a as)
      have hmin : ∀ y ∈ a :: as, listMin a as ≤ y := fun y hy => listMin_le_of_mem hy
      rw [buildFuel_cons]
      generalize listMin a as = m at hEq hl hr hnot hmin ⊢
      generalize (splitAtFirst m (a :: as)).1 = l at hEq hl hnot ⊢
      generalize (splitAtFirst m (a :: as)).2 = r at hEq hr ⊢
      generalize a :: as = xs at hEq hl hr hmin hn hb ⊢
      subst hEq
      simp only [List.length_append, List.length_cons] at hb hl hr hn
      have hnum : (buildFuel n l).numNodes = l.length := by
        rw [BinarySearchTree.numNodes_eq_length_inorder, inorder_buildFuel n l (by omega)]
      rw [mergeMinima, hnum]
      have h1 := isAllMinima_mergeMinima_buildFuel n l (bs.take (l.length + 1)) (by omega)
        (by rw [List.length_take]; omega)
      have h2 := isAllMinima_mergeMinima_buildFuel n r (bs.drop (l.length + 1)) (by omega)
        (by rw [List.length_drop]; omega)
      have hlt : ∀ x ∈ l, m < x := fun x hx =>
        lt_of_le_of_ne (hmin x (by simp [hx])) (by rintro rfl; exact hnot hx)
      have hle : ∀ x ∈ r, m ≤ x := fun x hx => hmin x (by simp [hx])
      have hbs := List.take_append_drop (l.length + 1) bs
      generalize mergeMinima (buildFuel n l) (bs.take (l.length + 1)) = t₁ at h1 ⊢
      generalize mergeMinima (buildFuel n r) (bs.drop (l.length + 1)) = t₂ at h2 ⊢
      generalize bs.take (l.length + 1) = b₁ at h1 hbs
      generalize bs.drop (l.length + 1) = b₂ at h2 hbs
      subst hbs
      -- The right subtree stays one child when its values are all larger than `m`.
      have single : (∀ x ∈ r, m < x) → IsAllMinima (l ++ m :: r) (b₁ ++ b₂) (.node m [t₁, t₂]) := by
        intro hr'
        have := IsAllMinima.node m [(l, b₁, t₁), (r, b₂, t₂)] (by simp)
          (by simpa using ⟨hlt, hr'⟩) (by simpa using ⟨h1, h2⟩)
        simpa using this
      cases h2 with
      | leaf b => simpa only [absorb] using single (by simp)
      | node k parts two lt sub =>
        obtain ⟨hk1, hk2⟩ := mem_intercalate lt
        rw [absorb]
        split_ifs with hkm
        · subst hkm
          have := IsAllMinima.node k ((l, b₁, t₁) :: parts) (by simp; omega)
            (by simpa using ⟨hlt, by simpa using lt⟩) (by simpa using ⟨h1, by simpa using sub⟩)
          rw [List.map_cons, List.intercalate_cons_of_ne_nil (by
            intro h
            rw [List.map_eq_nil_iff] at h
            simp [h] at two)] at this
          simpa using this
        · exact single fun x hx =>
            (lt_of_le_of_ne (hle k (hk2 two)) (Ne.symm hkm)).trans_le (hk1 x hx)

/-- **The merged Cartesian tree is the Cartesian tree with all minima.** Let $xs$ be a list over a
linear order, $bs$ a list over a type with a default element, and $t$ a multiway tree. Then $t$ is a
Cartesian tree with all minima of $xs$ with leaves $bs$ if and only if $bs$ has one entry more than
$xs$ and $t$ is the tree obtained from the Cartesian tree of $xs$ by merging equal keys on right
edges, with the entries of $bs$ as leaves. In particular $xs$ and $bs$ determine $t$. -/
theorem isAllMinima_iff [Inhabited β] {xs : List α} {bs : List β} {t : MultiwayTree α β} :
    IsAllMinima xs bs t ↔ bs.length = xs.length + 1 ∧ t = buildAllMinima xs bs := by
  constructor
  · intro h
    exact ⟨h.length_eq, h.unique (isAllMinima_mergeMinima_buildFuel _ _ _ le_rfl h.length_eq)⟩
  · rintro ⟨h, rfl⟩
    exact isAllMinima_mergeMinima_buildFuel _ _ _ le_rfl h

end Cslib.Algorithms.Lean.CartesianTree
