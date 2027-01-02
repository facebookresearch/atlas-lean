/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Greedy.HuffmanOptimality

/-!
# The two-queue Huffman construction

Huffman's algorithm on weights given in nondecreasing order, with two first-in first-out queues in
place of a priority queue. One queue holds the unmerged leaves in input order and the other the
merged trees in creation order. A step twice removes the front of the first queue if its weight is
at most that of the front of the second queue, and otherwise the front of the second queue; if only
one queue is nonempty, it removes that front. It then appends the merge of the two removed trees to
the second queue.

## Main definitions

* `popLighter?`, `twoQueueRun?`, `twoQueue?`: the construction for any items with weights and a
  merge operation.
* `twoQueueHuffman`: the construction for the symbols and natural weights of `huffman`.

## Main results

* `twoQueueRun?_sorted`: let weights lie in a linearly ordered additive commutative monoid with
  monotone addition, and let merging add weights. If the first queue starts with nonnegative weights
  in nondecreasing order and the second one empty, the second queue is sorted after every step.
* `twoQueueHuffman_eq_huffman`: on distinct symbols, with decidable equality, and weights in
  nondecreasing order, the construction returns the result of `huffman`.
* `twoQueue?_weightTree_optimal`: for a nonempty list of nonnegative real weights in nondecreasing
  order it returns a tree of minimum weighted external path length.
* `twoQueueHuffman_optimal`: for a nonempty list of symbols with natural weights in nondecreasing
  order, repetitions of symbols allowed, it returns a tree of minimum weighted path length.

## References

* J. van Leeuwen, *On the Construction of Huffman Trees*, ICALP 1976 (not read; unverified)
-/

@[expose] public section

namespace Cslib.Algorithms.Lean

universe u v

section Queues

variable {T : Type u} {W : Type v}

/-- **Removing the lighter of two fronts.** Given a weight for each item and two queues, listed from
the front, remove one front item and return it with the two remaining queues. If only one queue is
nonempty, its front is removed. If both are nonempty, the front of the first queue is removed when
its weight is at most that of the front of the second queue, and otherwise the front of the second
queue is removed. If both queues are empty there is no result. Here "at most" is the given relation
$\le$ on weights, which need not be an order. If it is a linear order, the removed front is a
lightest front. -/
def popLighter? [LE W] [DecidableLE W] (weight : T → W) :
    List T → List T → Option (T × List T × List T)
  | [], [] => none
  | x :: leaves, [] => some (x, leaves, [])
  | [], y :: merged => some (y, [], merged)
  | x :: leaves, y :: merged =>
      if weight x ≤ weight y then some (x, leaves, y :: merged)
      else some (y, x :: leaves, merged)

/-- **Steps of the two-queue construction.** Given a weight for each item, a merge operation on
items, a number $k$ of steps and two queues, perform $k$ steps and return the two queues reached.
One step removes a front, giving $x$, then one of the new fronts, giving $y$, and appends the merge
of $x$ and $y$ to the back of the second queue. When both queues have a front, the front of the
first queue is the one removed exactly when its weight compares $\le$ the weight of the front of the
second queue; when only one queue has a front, that front is removed. The relation $\le$ on weights
need not be an order; if it is reflexive, equal weights favor the first queue. There is no result
when a step finds fewer than two items in the queues. -/
def twoQueueRun? [LE W] [DecidableLE W] (weight : T → W) (merge : T → T → T) :
    ℕ → List T → List T → Option (List T × List T)
  | 0, leaves, merged => some (leaves, merged)
  | k + 1, leaves, merged =>
      match popLighter? weight leaves merged with
      | none => none
      | some (x, leaves, merged) =>
          match popLighter? weight leaves merged with
          | none => none
          | some (y, leaves, merged) =>
              twoQueueRun? weight merge k leaves (merged ++ [merge x y])

/-- **Two-queue construction.** Given a weight for each item, a merge operation on items and a list
of $n$ items, put the items in the first queue in list order and nothing in the second queue,
perform $n - 1$ two-queue steps, and return the item that is then left. There is no result on the
empty list. -/
def twoQueue? [LE W] [DecidableLE W] (weight : T → W) (merge : T → T → T) (leaves : List T) :
    Option T :=
  (twoQueueRun? weight merge (leaves.length - 1) leaves []).bind fun queues =>
    (popLighter? weight queues.1 queues.2).map Prod.fst

-- A map that preserves the order of weights commutes with removing the lighter front.
private lemma popLighter?_map {T' W' : Type*} [LE W] [DecidableLE W] [LE W'] [DecidableLE W']
    {weight : T → W} {weight' : T' → W'} (f : T' → T)
    (hf : ∀ x y, weight (f x) ≤ weight (f y) ↔ weight' x ≤ weight' y) (leaves merged : List T') :
    popLighter? weight (leaves.map f) (merged.map f) =
      (popLighter? weight' leaves merged).map fun r => (f r.1, r.2.1.map f, r.2.2.map f) := by
  cases leaves <;> cases merged <;> simp only [List.map_nil, List.map_cons, popLighter?, hf]
  · rfl
  · rfl
  · rfl
  · split <;> rfl

-- A map that preserves the order of weights and the merge commutes with the construction.
private lemma twoQueue?_map {T' W' : Type*} [LE W] [DecidableLE W] [LE W'] [DecidableLE W']
    {weight : T → W} {weight' : T' → W'} {merge : T → T → T} {merge' : T' → T' → T'} (f : T' → T)
    (hf : ∀ x y, weight (f x) ≤ weight (f y) ↔ weight' x ≤ weight' y)
    (hmerge : ∀ x y, f (merge' x y) = merge (f x) (f y)) (leaves : List T') :
    twoQueue? weight merge (leaves.map f) = (twoQueue? weight' merge' leaves).map f := by
  have hrun : ∀ (k : ℕ) (leaves merged : List T'),
      twoQueueRun? weight merge k (leaves.map f) (merged.map f) =
        (twoQueueRun? weight' merge' k leaves merged).map fun q => (q.1.map f, q.2.map f) := by
    intro k
    induction k with
    | zero => exact fun _ _ => rfl
    | succ k ih =>
        intro leaves merged
        rw [twoQueueRun?, twoQueueRun?, popLighter?_map f hf]
        rcases popLighter? weight' leaves merged with _ | ⟨x, leaves₁, merged₁⟩
        · rfl
        · simp only [Option.map_some, popLighter?_map f hf]
          rcases popLighter? weight' leaves₁ merged₁ with _ | ⟨y, leaves₂, merged₂⟩
          · rfl
          · simpa [hmerge] using ih leaves₂ (merged₂ ++ [merge' x y])
  have hnil := hrun (leaves.length - 1) leaves []
  rw [List.map_nil] at hnil
  rw [twoQueue?, twoQueue?, List.length_map, hnil]
  rcases twoQueueRun? weight' merge' (leaves.length - 1) leaves [] with _ | ⟨leaves', merged'⟩
  · rfl
  · simp only [Option.map_some, Option.bind_some, popLighter?_map f hf, Option.map_map]
    rfl

/-- Removing the lighter front succeeds whenever the two queues hold at least one item. -/
theorem popLighter?_isSome [LE W] [DecidableLE W] (weight : T → W) {leaves merged : List T}
    (h : 0 < (leaves ++ merged).length) :
    ∃ x leaves' merged', popLighter? weight leaves merged = some (x, leaves', merged') := by
  rcases leaves with _ | ⟨x, leaves⟩ <;> rcases merged with _ | ⟨y, merged⟩
  · simp at h
  · exact ⟨_, _, _, rfl⟩
  · exact ⟨_, _, _, rfl⟩
  · rw [popLighter?]
    split <;> exact ⟨_, _, _, rfl⟩

variable [LinearOrder W] {weight : T → W} {leaves merged leaves' merged' : List T} {x : T}

/-- Removing the lighter front removes exactly one item: if it returns an item and two queues, then
that item followed by the items of the returned queues is a permutation of the items of the given
queues. The queues need not be sorted. -/
theorem popLighter?_perm {W' : Type*} [LE W'] [DecidableLE W'] {weight : T → W'}
    (h : popLighter? weight leaves merged = some (x, leaves', merged')) :
    (x :: (leaves' ++ merged')).Perm (leaves ++ merged) := by
  rcases leaves with _ | ⟨a, leaves⟩ <;> rcases merged with _ | ⟨b, merged⟩
  · simp [popLighter?] at h
  · obtain ⟨rfl, rfl, rfl⟩ : b = x ∧ [] = leaves' ∧ merged = merged' := by
      simpa [popLighter?] using h
    exact .refl _
  · obtain ⟨rfl, rfl, rfl⟩ : a = x ∧ leaves = leaves' ∧ [] = merged' := by
      simpa [popLighter?] using h
    exact .refl _
  · rw [popLighter?] at h
    split at h
    · obtain ⟨rfl, rfl, rfl⟩ : a = x ∧ leaves = leaves' ∧ b :: merged = merged' := by simpa using h
      exact .refl _
    · obtain ⟨rfl, rfl, rfl⟩ : b = x ∧ a :: leaves = leaves' ∧ merged = merged' := by simpa using h
      exact List.perm_middle.symm

-- When both queues are sorted by weight, the removed front is lightest: it comes from the first
-- queue and is at most every item of the second, or it comes from the second queue and is strictly
-- lighter than every item of the first.
private lemma popLighter?_cases (hleaves : leaves.Pairwise (weight · ≤ weight ·))
    (hmerged : merged.Pairwise (weight · ≤ weight ·))
    (h : popLighter? weight leaves merged = some (x, leaves', merged')) :
    (leaves = x :: leaves' ∧ merged = merged' ∧ ∀ z ∈ merged, weight x ≤ weight z) ∨
      (leaves = leaves' ∧ merged = x :: merged' ∧ ∀ z ∈ leaves, weight x < weight z) := by
  rcases leaves with _ | ⟨a, leaves⟩ <;> rcases merged with _ | ⟨b, merged⟩
  · simp [popLighter?] at h
  · obtain ⟨rfl, rfl, rfl⟩ : b = x ∧ [] = leaves' ∧ merged = merged' := by
      simpa [popLighter?] using h
    exact .inr ⟨rfl, rfl, by simp⟩
  · obtain ⟨rfl, rfl, rfl⟩ : a = x ∧ leaves = leaves' ∧ [] = merged' := by
      simpa [popLighter?] using h
    exact .inl ⟨rfl, rfl, by simp⟩
  · rw [List.pairwise_cons] at hleaves hmerged
    rw [popLighter?] at h
    split at h
    · rename_i hab
      obtain ⟨rfl, rfl, rfl⟩ : a = x ∧ leaves = leaves' ∧ b :: merged = merged' := by simpa using h
      exact .inl ⟨rfl, rfl, List.forall_mem_cons.mpr ⟨hab, fun z hz => hab.trans (hmerged.1 z hz)⟩⟩
    · rename_i hab
      obtain ⟨rfl, rfl, rfl⟩ : b = x ∧ a :: leaves = leaves' ∧ merged = merged' := by simpa using h
      rw [not_le] at hab
      exact .inr ⟨rfl, rfl,
        List.forall_mem_cons.mpr ⟨hab, fun z hz => hab.trans_le (hleaves.1 z hz)⟩⟩

-- When both queues are sorted by weight, removing the lighter front keeps them sorted, removes
-- one item, and leaves only items at least as heavy.
private lemma popLighter?_spec (hleaves : leaves.Pairwise (weight · ≤ weight ·))
    (hmerged : merged.Pairwise (weight · ≤ weight ·))
    (h : popLighter? weight leaves merged = some (x, leaves', merged')) :
    leaves'.Pairwise (weight · ≤ weight ·) ∧ merged'.Pairwise (weight · ≤ weight ·) ∧
      (x :: (leaves' ++ merged')).Perm (leaves ++ merged) ∧
      (∀ z ∈ leaves' ++ merged', weight x ≤ weight z) ∧ merged' ⊆ merged := by
  rcases popLighter?_cases hleaves hmerged h with ⟨rfl, rfl, hx⟩ | ⟨rfl, rfl, hx⟩
  · rw [List.pairwise_cons] at hleaves
    exact ⟨hleaves.2, hmerged, .refl _,
      fun z hz => (List.mem_append.mp hz).elim (hleaves.1 z) (hx z), List.Subset.refl _⟩
  · rw [List.pairwise_cons] at hmerged
    exact ⟨hleaves, hmerged.2, List.perm_middle.symm,
      fun z hz => (List.mem_append.mp hz).elim (fun hz => (hx z hz).le) (hmerged.1 z),
      List.subset_cons_self _ _⟩

variable [AddCommMonoid W]

/-- The invariant of the two-queue construction: both queues are sorted by weight, and some
nonnegative $c$ is at most every weight while $c + c$ is at least every weight in the second
queue. -/
private structure Queues (weight : T → W) (leaves merged : List T) : Prop where
  sorted₁ : leaves.Pairwise (weight · ≤ weight ·)
  sorted₂ : merged.Pairwise (weight · ≤ weight ·)
  bound : ∃ c, 0 ≤ c ∧ (∀ x ∈ leaves ++ merged, c ≤ weight x) ∧ ∀ y ∈ merged, weight y ≤ c + c

private lemma Queues.initial (hleaves : leaves.Pairwise (weight · ≤ weight ·))
    (hnonneg : ∀ x ∈ leaves, 0 ≤ weight x) : Queues weight leaves [] :=
  ⟨hleaves, .nil, 0, le_rfl, by simpa using hnonneg, by simp⟩

-- One step from two sorted queues within the bound of `Queues`: the two removed items are lightest
-- in order, and appending an item of their total weight restores the invariant.
private lemma Queues.step [IsOrderedAddMonoid W] {y : T} {leaves₁ merged₁ : List T}
    (h : Queues weight leaves merged)
    (hx : popLighter? weight leaves merged = some (x, leaves₁, merged₁))
    (hy : popLighter? weight leaves₁ merged₁ = some (y, leaves', merged')) :
    weight x ≤ weight y ∧ (∀ z ∈ leaves' ++ merged', weight y ≤ weight z) ∧
      (x :: y :: (leaves' ++ merged')).Perm (leaves ++ merged) ∧
      ∀ m, weight m = weight x + weight y → Queues weight leaves' (merged' ++ [m]) := by
  obtain ⟨c, hc, hlow, hhigh⟩ := h.bound
  obtain ⟨hl₁, hm₁, hperm₁, hle₁, hsub₁⟩ := popLighter?_spec h.sorted₁ h.sorted₂ hx
  obtain ⟨hl₂, hm₂, hperm₂, hle₂, hsub₂⟩ := popLighter?_spec hl₁ hm₁ hy
  have hxy : weight x ≤ weight y := hle₁ y (hperm₂.subset List.mem_cons_self)
  have hcx : c ≤ weight x := hlow x (hperm₁.subset List.mem_cons_self)
  have hold : ∀ z ∈ merged', weight z ≤ c + c := fun z hz => hhigh z (hsub₁ (hsub₂ hz))
  refine ⟨hxy, hle₂, (hperm₂.cons x).trans hperm₁, fun m hm => ⟨hl₂, ?_, ?_⟩⟩
  · refine List.pairwise_append.mpr ⟨hm₂, List.pairwise_singleton _ _, fun z hz m' hm' => ?_⟩
    rw [List.mem_singleton.mp hm', hm]
    exact (hold z hz).trans (add_le_add hcx (hcx.trans hxy))
  · have hcy := hcx.trans hxy
    refine ⟨weight y, hc.trans hcy, fun z hz => ?_, fun z hz => ?_⟩
    · rw [← List.append_assoc, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact hle₂ z hz
      · rw [hm]
        exact le_add_of_nonneg_left (hc.trans hcx)
    · rw [List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact (hold z hz).trans (add_le_add hcy hcy)
      · rw [hm]
        exact add_le_add hxy le_rfl

/-- **The second queue stays sorted.** Let weights lie in a linearly ordered additive commutative
monoid in which addition is monotone, let the merge of any two items weigh the sum of their weights,
and let a list of items have nonnegative weights in nondecreasing order. If $k$ steps of the
two-queue construction, started with the list as first queue and an empty second queue, lead to two
queues, then the weights in the second queue are in nondecreasing order. -/
theorem twoQueueRun?_sorted [IsOrderedAddMonoid W] {merge : T → T → T}
    (hmerge : ∀ x y, weight (merge x y) = weight x + weight y)
    (hleaves : leaves.Pairwise (weight · ≤ weight ·)) (hnonneg : ∀ x ∈ leaves, 0 ≤ weight x)
    {k : ℕ} (h : twoQueueRun? weight merge k leaves [] = some (leaves', merged')) :
    merged'.Pairwise (weight · ≤ weight ·) := by
  suffices hgen : ∀ (k : ℕ) (l m : List T), Queues weight l m →
      twoQueueRun? weight merge k l m = some (leaves', merged') → Queues weight leaves' merged' from
    (hgen k _ _ (.initial hleaves hnonneg) h).sorted₂
  intro k
  induction k with
  | zero =>
      intro l m hq h
      simp only [twoQueueRun?, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hq
  | succ k ih =>
      intro l m hq h
      rw [twoQueueRun?] at h
      split at h
      · contradiction
      · rename_i x l₁ m₁ hx
        split at h
        · contradiction
        · rename_i y l₂ m₂ hy
          exact ih _ _ ((hq.step hx hy).2.2.2 _ (hmerge x y)) h

end Queues

/-- **Two-queue Huffman construction.** For a list of $n$ pairs of a symbol and a natural-number
weight, make each pair a leaf, put the leaves in the first queue in list order and nothing in the
second queue, and perform $n - 1$ steps. Each step twice removes the lighter of the two fronts, the
front of the first queue on equal weights and the only front when one queue is empty, and appends to
the second queue the fork whose left subtree is the first removed tree and whose right subtree is
the second. The result is the tree that is then left; there is none on the empty list. The weight of
a tree is its total leaf weight. The list need not be sorted for the construction to run. -/
def twoQueueHuffman {α : Type u} (input : List (α × ℕ)) : Option (HuffmanTree α) :=
  twoQueue? HuffmanTree.totalWeight HuffmanTree.fork (input.map fun x => .leaf x.1 x.2)

section Huffman

variable {α : Type u}

/-- The heap and the table of the loop of `huffman` hold exactly the work items of a list. -/
private structure Holds (nextSerial : ℕ) (heap : MinHeap HuffmanPriority)
    (table : Array (Option (HuffmanWorkItem α))) (items : List (HuffmanWorkItem α)) : Prop where
  heap : heap.elements = (items.map HuffmanWorkItem.priority : Multiset HuffmanPriority)
  size : table.size = nextSerial
  nodup : (items.map fun x => x.priority.serial).Nodup
  stored : ∀ x ∈ items, table[x.priority.serial]? = some (some x)
  cells : ∀ i x, table[i]? = some (some x) → x ∈ items ∧ x.priority.serial = i

variable {nextSerial : ℕ} {heap : MinHeap HuffmanPriority}
  {table : Array (Option (HuffmanWorkItem α))} {items items' : List (HuffmanWorkItem α)}
  {x : HuffmanWorkItem α}

private lemma Holds.perm (h : Holds nextSerial heap table items) (hperm : items.Perm items') :
    Holds nextSerial heap table items' where
  heap := h.heap.trans (Multiset.coe_eq_coe.mpr (hperm.map _))
  size := h.size
  nodup := (hperm.map _).nodup_iff.mp h.nodup
  stored x hx := h.stored x (hperm.mem_iff.mpr hx)
  cells i x hx := ⟨hperm.mem_iff.mp (h.cells i x hx).1, (h.cells i x hx).2⟩

-- An item of least priority is what the heap extracts and what its serial then takes.
private lemma Holds.take (h : Holds nextSerial heap table (x :: items))
    (hmin : ∀ y ∈ items, x.priority ≤ y.priority) :
    ∃ heap' table', heap.extractMin = some (x.priority, heap') ∧
      takeSerial? x.priority.serial table = some (x.tree, table') ∧
      Holds nextSerial heap' table' items := by
  have hx := h.stored x List.mem_cons_self
  rcases hextract : heap.extractMin with _ | ⟨p, heap'⟩
  · have hempty := (heap.extractMin_eq_none_iff).mp hextract
    have hcard := congrArg Multiset.card h.heap
    simp [MinHeap.elements, hempty] at hcard
  have hpx : p = x.priority := by
    have hp := heap.extractMin_mem hextract
    rw [h.heap, Multiset.mem_coe, List.map_cons, List.mem_cons] at hp
    refine le_antisymm (heap.extractMin_le hextract (by rw [h.heap]; simp)) ?_
    rcases hp with rfl | hp
    · exact le_rfl
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
      exact hmin y hy
  subst hpx
  have hheap := heap.extractMin_cons_elements hextract
  rw [h.heap, List.map_cons, ← Multiset.cons_coe, Multiset.cons_inj_right] at hheap
  have hnodup := h.nodup
  rw [List.map_cons, List.nodup_cons] at hnodup
  refine ⟨heap', table.setIfInBounds x.priority.serial none, rfl, by simp [takeSerial?, hx], hheap,
    by simpa using h.size, hnodup.2, fun y hy => ?_, fun i y hy => ?_⟩
  · have hne : x.priority.serial ≠ y.priority.serial := fun he =>
      hnodup.1 (List.mem_map.mpr ⟨y, hy, he.symm⟩)
    rw [Array.getElem?_setIfInBounds_ne hne]
    exact h.stored y (List.mem_cons_of_mem _ hy)
  · by_cases hi : x.priority.serial = i
    · subst hi
      rw [Array.getElem?_setIfInBounds, ite_eq_left rfl] at hy
      split at hy <;> simp at hy
    · rw [Array.getElem?_setIfInBounds_ne hi] at hy
      obtain ⟨hmem, hserial⟩ := h.cells i y hy
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact absurd hserial hi
      · exact ⟨hmem, hserial⟩

private lemma Holds.serial_lt (h : Holds nextSerial heap table items) (hx : x ∈ items) :
    x.priority.serial < nextSerial := by
  rw [← h.size]
  exact (Array.getElem?_eq_some_iff.mp (h.stored x hx)).1

private lemma Holds.push (h : Holds nextSerial heap table items)
    (hx : x.priority.serial = nextSerial) :
    Holds (nextSerial + 1) (heap.push x.priority) (table.push (some x)) (x :: items) where
  heap := by rw [heap.elements_push, h.heap]; rfl
  size := by rw [Array.size_push, h.size]
  nodup := by
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, h.nodup⟩
    obtain ⟨y, hy, he⟩ := List.mem_map.mp hmem
    have := h.serial_lt hy
    omega
  stored y hy := by
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [Array.getElem?_push, h.size, ite_eq_left hx]
    · have := h.serial_lt hy
      rw [Array.getElem?_push, h.size, ite_eq_right (by omega)]
      exact h.stored y hy
  cells i y hy := by
    rw [Array.getElem?_push, h.size] at hy
    split at hy
    · simp only [Option.some.injEq] at hy
      subst hy
      exact ⟨List.mem_cons_self, by omega⟩
    · exact ⟨List.mem_cons_of_mem _ (h.cells i y hy).1, (h.cells i y hy).2⟩

private lemma priority_le {p q : HuffmanPriority} (hw : p.weight ≤ q.weight)
    (hs : p.serial < q.serial ∨ p.weight < q.weight) : p ≤ q := by
  change toLex (p.weight, p.serial) ≤ toLex (q.weight, q.serial)
  rw [Prod.Lex.toLex_le_toLex]
  dsimp only
  omega

/-- What the loop of `huffman` and the two-queue construction share: the work items in the two
queues are the ones the loop holds, priorities carry tree weights, and serials increase along the
first queue and then along the second. -/
private structure Matches (nextSerial : ℕ) (heap : MinHeap HuffmanPriority)
    (table : Array (Option (HuffmanWorkItem α))) (leaves merged : List (HuffmanWorkItem α)) :
    Prop where
  holds : Holds nextSerial heap table (leaves ++ merged)
  queues : Queues (fun x => x.tree.totalWeight) leaves merged
  weight : ∀ x ∈ leaves ++ merged, x.priority.weight = x.tree.totalWeight
  serial : (leaves ++ merged).Pairwise fun x y => x.priority.serial < y.priority.serial

-- The lighter front has the least priority among all queued work items.
private lemma Matches.pop {leaves merged leaves' merged' : List (HuffmanWorkItem α)}
    (h : Matches nextSerial heap table leaves merged)
    (hx : popLighter? (fun x => x.tree.totalWeight) leaves merged = some (x, leaves', merged')) :
    (∀ y ∈ leaves' ++ merged', x.priority ≤ y.priority) ∧
      (leaves' ++ merged').Pairwise (fun x y => x.priority.serial < y.priority.serial) ∧
      ∀ y ∈ leaves' ++ merged', y.priority.weight = y.tree.totalWeight := by
  obtain ⟨-, -, hperm, hle, -⟩ := popLighter?_spec h.queues.sorted₁ h.queues.sorted₂ hx
  have hwx := h.weight x (hperm.subset List.mem_cons_self)
  have hw : ∀ y ∈ leaves' ++ merged', y.priority.weight = y.tree.totalWeight := fun y hy =>
    h.weight y (hperm.subset (List.mem_cons_of_mem _ hy))
  have hserial := h.serial
  rcases popLighter?_cases h.queues.sorted₁ h.queues.sorted₂ hx with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, hlt⟩
  · rw [List.cons_append, List.pairwise_cons] at hserial
    exact ⟨fun y hy => priority_le (by rw [hwx, hw y hy]; exact hle y hy) (.inl (hserial.1 y hy)),
      hserial.2, hw⟩
  · rw [List.pairwise_append, List.pairwise_cons] at hserial
    refine ⟨fun y hy => priority_le (by rw [hwx, hw y hy]; exact hle y hy) ?_,
      List.pairwise_append.mpr ⟨hserial.1, hserial.2.1.2,
        fun a ha b hb => hserial.2.2 a ha b (List.mem_cons_of_mem _ hb)⟩, hw⟩
    rcases List.mem_append.mp hy with hy' | hy'
    · right
      rw [hwx, hw y hy]
      exact hlt y hy'
    · exact .inl (hserial.2.1.1 y hy')

private lemma popLighter?_tree (leaves merged : List (HuffmanWorkItem α)) :
    popLighter? HuffmanTree.totalWeight (leaves.map HuffmanWorkItem.tree)
        (merged.map HuffmanWorkItem.tree) =
      (popLighter? (fun x : HuffmanWorkItem α => x.tree.totalWeight) leaves merged).map
        fun r => (r.1.tree, r.2.1.map HuffmanWorkItem.tree, r.2.2.map HuffmanWorkItem.tree) :=
  popLighter?_map HuffmanWorkItem.tree (fun _ _ => Iff.rfl) leaves merged

private lemma huffmanLoop_eq (fuel : ℕ) :
    ∀ {nextSerial : ℕ} {heap : MinHeap HuffmanPriority}
      {table : Array (Option (HuffmanWorkItem α))} {leaves merged : List (HuffmanWorkItem α)},
      Matches nextSerial heap table leaves merged → (leaves ++ merged).length = fuel + 1 →
      huffmanLoop fuel nextSerial heap table =
        (twoQueueRun? HuffmanTree.totalWeight HuffmanTree.fork fuel
          (leaves.map HuffmanWorkItem.tree) (merged.map HuffmanWorkItem.tree)).bind fun queues =>
            (popLighter? HuffmanTree.totalWeight queues.1 queues.2).map Prod.fst := by
  induction fuel with
  | zero =>
      intro nextSerial heap table leaves merged h hlen
      obtain ⟨x, leaves', merged', hx⟩ :=
        popLighter?_isSome (fun x : HuffmanWorkItem α => x.tree.totalWeight)
          (leaves := leaves) (merged := merged) (by omega)
      obtain ⟨-, -, hperm, -, -⟩ := popLighter?_spec h.queues.sorted₁ h.queues.sorted₂ hx
      have hnil : leaves' ++ merged' = [] := List.length_eq_zero_iff.mp (by
        have := hperm.length_eq
        rw [List.length_cons] at this
        omega)
      obtain ⟨heap', table', hextract, htake, hheld⟩ :=
        (h.holds.perm hperm.symm).take (h.pop hx).1
      rw [hnil] at hheld
      have hheap : heap'.data.isEmpty = true := by
        have hcard := congrArg Multiset.card hheld.heap
        simpa [MinHeap.elements] using hcard
      have hforest : (huffmanTableForest table').isEmpty = true := by
        rw [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem]
        intro y hy
        obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp
          (show some y ∈ table'.toList by simpa [huffmanTableForest] using hy)
        have := (hheld.cells i y (by
          rw [← Array.getElem?_toList, List.getElem?_eq_getElem hi, hget])).1
        simp at this
      simp [huffmanLoop, hextract, htake, hheap, hforest, twoQueueRun?, popLighter?_tree, hx]
  | succ fuel ih =>
      intro nextSerial heap table leaves merged h hlen
      obtain ⟨x, leaves₁, merged₁, hx⟩ :=
        popLighter?_isSome (fun x : HuffmanWorkItem α => x.tree.totalWeight)
          (leaves := leaves) (merged := merged) (by omega)
      obtain ⟨hl₁, hm₁, hperm₁, -, -⟩ := popLighter?_spec h.queues.sorted₁ h.queues.sorted₂ hx
      have hlen₁ := hperm₁.length_eq
      rw [List.length_cons] at hlen₁
      obtain ⟨y, leaves₂, merged₂, hy⟩ :=
        popLighter?_isSome (fun x : HuffmanWorkItem α => x.tree.totalWeight)
          (leaves := leaves₁) (merged := merged₁) (by omega)
      obtain ⟨-, -, hperm₂, -, -⟩ := popLighter?_spec hl₁ hm₁ hy
      have hlen₂ := hperm₂.length_eq
      rw [List.length_cons] at hlen₂
      obtain ⟨hmin₁, hserial₁, hweight₁⟩ := h.pop hx
      obtain ⟨heap₁, table₁, hextract₁, htake₁, hheld₁⟩ :=
        (h.holds.perm hperm₁.symm).take hmin₁
      obtain ⟨c, hc, hlow, hhigh⟩ := h.queues.bound
      have hmatch₁ : Matches nextSerial heap₁ table₁ leaves₁ merged₁ :=
        ⟨hheld₁, ⟨hl₁, hm₁, c, hc, fun z hz => hlow z (hperm₁.subset (List.mem_cons_of_mem _ hz)),
          fun z hz => hhigh z ((popLighter?_spec h.queues.sorted₁ h.queues.sorted₂ hx).2.2.2.2 hz)⟩,
          hweight₁, hserial₁⟩
      obtain ⟨hmin₂, hserial₂, hweight₂⟩ := hmatch₁.pop hy
      obtain ⟨heap₂, table₂, hextract₂, htake₂, hheld₂⟩ := (hheld₁.perm hperm₂.symm).take hmin₂
      have hwx := h.weight x (hperm₁.subset List.mem_cons_self)
      have hwy := hweight₁ y (hperm₂.subset List.mem_cons_self)
      let m : HuffmanWorkItem α :=
        ⟨⟨x.priority.weight + y.priority.weight, nextSerial⟩, .fork x.tree y.tree⟩
      have hm : m.tree.totalWeight = x.tree.totalWeight + y.tree.totalWeight := rfl
      have hmatch : Matches (nextSerial + 1) (heap₂.push m.priority) (table₂.push (some m))
          leaves₂ (merged₂ ++ [m]) := by
        refine ⟨(hheld₂.push (x := m) rfl).perm ?_, (h.queues.step hx hy).2.2.2 m hm, ?_, ?_⟩
        · rw [← List.append_assoc]
          exact (List.perm_append_singleton _ _).symm
        · rw [← List.append_assoc]
          intro z hz
          rcases List.mem_append.mp hz with hz | hz
          · exact hweight₂ z hz
          · rw [List.mem_singleton.mp hz, hm, ← hwx, ← hwy]
        · rw [← List.append_assoc]
          refine List.pairwise_append.mpr ⟨hserial₂, List.pairwise_singleton _ _, ?_⟩
          intro z hz m' hm'
          rw [List.mem_singleton.mp hm']
          exact hheld₂.serial_lt hz
      have hrec := ih hmatch (by
        rw [← List.append_assoc, List.length_append, List.length_singleton]
        omega)
      simp only [huffmanLoop, extractTwoMin?, hextract₁, hextract₂, htake₁, htake₂]
      refine hrec.trans ?_
      simp [twoQueueRun?, popLighter?_tree, hx, hy, m]

private lemma initialHuffmanForestFrom_append (start : ℕ) (input : List (α × ℕ)) (a : α × ℕ) :
    initialHuffmanForestFrom start (input ++ [a]) = initialHuffmanForestFrom start input ++
      [⟨⟨a.2, start + input.length⟩, .leaf a.1 a.2⟩] := by
  induction input generalizing start with
  | nil => rfl
  | cons b input ih =>
      rw [List.cons_append, initialHuffmanForestFrom, ih, initialHuffmanForestFrom,
        List.cons_append, List.length_cons, Nat.add_right_comm, Nat.add_assoc]

private lemma initialHuffmanForest_tree (start : ℕ) (input : List (α × ℕ)) :
    (initialHuffmanForestFrom start input).map HuffmanWorkItem.tree =
      input.map fun x => .leaf x.1 x.2 := by
  induction input generalizing start with
  | nil => rfl
  | cons b input ih => rw [initialHuffmanForestFrom, List.map_cons, ih, List.map_cons]

private lemma initialHuffmanForest_holds (input : List (α × ℕ)) :
    Holds input.length (huffmanHeapOfForest (initialHuffmanForest input))
      (initialHuffmanTable input) (initialHuffmanForest input) ∧
      (∀ x ∈ initialHuffmanForest input, x.priority.weight = x.tree.totalWeight) ∧
      (initialHuffmanForest input).Pairwise
        fun x y => x.priority.serial < y.priority.serial := by
  induction input using List.reverseRecOn with
  | nil =>
      refine ⟨⟨rfl, rfl, .nil, by simp [initialHuffmanForest, initialHuffmanForestFrom],
        fun i x h => ?_⟩, by simp [initialHuffmanForest, initialHuffmanForestFrom], .nil⟩
      simp [initialHuffmanTable, initialHuffmanForest, initialHuffmanForestFrom] at h
  | append_singleton input a ih =>
      obtain ⟨hholds, hweight, hserial⟩ := ih
      have hforest : initialHuffmanForest (input ++ [a]) = initialHuffmanForest input ++
          [⟨⟨a.2, input.length⟩, .leaf a.1 a.2⟩] := by
        simpa [initialHuffmanForest] using initialHuffmanForestFrom_append 0 input a
      rw [initialHuffmanTable, hforest]
      refine ⟨?_, fun x hx => ?_, List.pairwise_append.mpr ⟨hserial, List.pairwise_singleton _ _,
        fun x hx y hy => ?_⟩⟩
      · have := (hholds.push (x := ⟨⟨a.2, input.length⟩, .leaf a.1 a.2⟩) rfl).perm
          (List.perm_append_singleton _ _).symm
        simpa [huffmanHeapOfForest, initialHuffmanTable] using this
      · rcases List.mem_append.mp hx with hx | hx
        · exact hweight x hx
        · rw [List.mem_singleton.mp hx]
          rfl
      · rw [List.mem_singleton.mp hy]
        exact hholds.serial_lt hx

/-- **Two queues run Huffman's algorithm.** For a list of pairs of a symbol and a natural-number
weight, over symbols with decidable equality, in which the symbols are distinct and the weights are
in nondecreasing order, the two-queue construction returns the same result as Huffman's algorithm
with a priority queue: the same tree, or no tree when the list is empty. -/
theorem twoQueueHuffman_eq_huffman [DecidableEq α] {input : List (α × ℕ)}
    (hnodup : (input.map Prod.fst).Nodup) (hsorted : (input.map Prod.snd).Pairwise (· ≤ ·)) :
    twoQueueHuffman input = huffman input := by
  rcases input with _ | ⟨a, input⟩
  · rfl
  obtain ⟨hholds, hweight, hserial⟩ := initialHuffmanForest_holds (a :: input)
  have htrees : (initialHuffmanForest (a :: input)).map HuffmanWorkItem.tree = _ :=
    initialHuffmanForest_tree 0 (a :: input)
  have hlen := congrArg List.length htrees
  rw [List.length_map, List.length_map] at hlen
  have hsort : (initialHuffmanForest (a :: input)).Pairwise
      fun x y => x.tree.totalWeight ≤ y.tree.totalWeight := by
    rw [← List.pairwise_map (f := HuffmanWorkItem.tree) (R := (·.totalWeight ≤ ·.totalWeight)),
      htrees, List.pairwise_map]
    exact List.pairwise_map.mp hsorted
  have hmatch : Matches (a :: input).length
      (huffmanHeapOfForest (initialHuffmanForest (a :: input))) (initialHuffmanTable (a :: input))
      (initialHuffmanForest (a :: input)) [] :=
    ⟨by simpa using hholds, .initial hsort fun _ _ => Nat.zero_le _, by simpa using hweight,
      by simpa using hserial⟩
  have hloop := huffmanLoop_eq input.length hmatch
    (by rw [List.append_nil, hlen, List.length_cons])
  rw [huffman, ite_eq_right (by simpa using hnodup), twoQueueHuffman, twoQueue?, List.length_map,
    List.length_cons, Nat.add_sub_cancel]
  rw [htrees] at hloop
  exact hloop.symm

end Huffman

-- The two-queue construction on weight trees whose queues meet `Queues`: it succeeds, keeps the
-- leaf weights, and its cost beyond the queued trees is that of a two-minimum merge trace.
private lemma twoQueue_mergeTrace (fuel : ℕ) :
    ∀ {leaves merged : List HuffmanWeightTree},
      Queues HuffmanWeightTree.totalWeight leaves merged → (leaves ++ merged).length = fuel + 1 →
      ∃ leaves' merged' tree rest cost,
        twoQueueRun? HuffmanWeightTree.totalWeight HuffmanWeightTree.fork fuel leaves merged =
          some (leaves', merged') ∧
        popLighter? HuffmanWeightTree.totalWeight leaves' merged' = some (tree, rest) ∧
        tree.weights = ((leaves ++ merged).map HuffmanWeightTree.weights).sum ∧
        HuffmanWeightTree.MergeTrace ((leaves ++ merged).map HuffmanWeightTree.totalWeight) cost ∧
        tree.pathCost = ((leaves ++ merged).map HuffmanWeightTree.pathCost).sum + cost := by
  induction fuel with
  | zero =>
      intro leaves merged h hlen
      obtain ⟨x, leaves', merged', hx⟩ := popLighter?_isSome HuffmanWeightTree.totalWeight
        (leaves := leaves) (merged := merged) (by omega)
      obtain ⟨-, -, hperm, -, -⟩ := popLighter?_spec h.sorted₁ h.sorted₂ hx
      have hnil : leaves' ++ merged' = [] := List.length_eq_zero_iff.mp (by
        have := hperm.length_eq
        rw [List.length_cons] at this
        omega)
      rw [hnil] at hperm
      refine ⟨leaves, merged, x, _, 0, rfl, hx, ?_, ?_, ?_⟩ <;> rw [← List.singleton_perm.mp hperm]
      · simp
      · simpa using HuffmanWeightTree.MergeTrace.singleton x.totalWeight
      · simp
  | succ fuel ih =>
      intro leaves merged h hlen
      obtain ⟨x, leaves₁, merged₁, hx⟩ := popLighter?_isSome HuffmanWeightTree.totalWeight
        (leaves := leaves) (merged := merged) (by omega)
      obtain ⟨-, -, hperm₁, -, -⟩ := popLighter?_spec h.sorted₁ h.sorted₂ hx
      have hlen₁ := hperm₁.length_eq
      rw [List.length_cons] at hlen₁
      obtain ⟨y, leaves₂, merged₂, hy⟩ := popLighter?_isSome HuffmanWeightTree.totalWeight
        (leaves := leaves₁) (merged := merged₁) (by omega)
      obtain ⟨hxy, hrest, hperm, hqueues⟩ := h.step hx hy
      have hlen₂ := hperm.length_eq
      simp only [List.length_cons] at hlen₂
      obtain ⟨leaves', merged', tree, rest, cost, hrun, hpop, hweights, htrace, hcost⟩ :=
        ih (hqueues (.fork x y) rfl) (by
          rw [← List.append_assoc, List.length_append, List.length_singleton]
          omega)
      have hnew := List.perm_append_singleton (HuffmanWeightTree.fork x y) (leaves₂ ++ merged₂)
      rw [← List.append_assoc] at hweights htrace hcost
      rw [(hnew.map _).sum_eq] at hweights hcost
      rw [Multiset.coe_eq_coe.mpr (hnew.map _)] at htrace
      refine ⟨leaves', merged', tree, rest, x.totalWeight + y.totalWeight + cost,
        by simp only [twoQueueRun?, hx, hy, hrun], hpop, ?_, ?_, ?_⟩
      · rw [hweights, ← (hperm.map _).sum_eq]
        simp [add_assoc]
      · rw [← Multiset.coe_eq_coe.mpr (hperm.map _)]
        refine .merge
          (rest := ((leaves₂ ++ merged₂).map HuffmanWeightTree.totalWeight : Multiset ℝ)) hxy
          (fun w hw => ?_) (by
            simpa only [List.map_cons, HuffmanWeightTree.totalWeight_fork, Multiset.cons_coe]
              using htrace)
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hw)
        exact hrest z hz
      · rw [hcost, ← (hperm.map _).sum_eq]
        simp only [List.map_cons, List.sum_cons, HuffmanWeightTree.pathCost_fork]
        ring

/-- **Two queues build an optimal tree for nonnegative real weights.** For a nonempty list of
nonnegative real weights in nondecreasing order, the two-queue construction on the leaves with these
weights, merging two trees into the fork with these subtrees and weighing a tree by its total leaf
weight, returns a tree $T$ whose multiset of leaf weights is that of the list. The weighted external
path length of $T$ is at most that of every full binary tree with the same multiset of leaf
weights. -/
theorem twoQueue?_weightTree_optimal {weights : List ℝ} (hne : weights ≠ [])
    (hnonneg : ∀ x ∈ weights, 0 ≤ x) (hsorted : weights.Pairwise (· ≤ ·)) :
    ∃ tree : HuffmanWeightTree,
      twoQueue? HuffmanWeightTree.totalWeight HuffmanWeightTree.fork
        (weights.map HuffmanWeightTree.leaf) = some tree ∧
      tree.weights = weights ∧
      ∀ competitor : HuffmanWeightTree, competitor.weights = weights →
        tree.pathCost ≤ competitor.pathCost := by
  have hlen : (weights.map HuffmanWeightTree.leaf ++ []).length = weights.length - 1 + 1 := by
    have := List.length_pos_iff.mpr hne
    simp only [List.append_nil, List.length_map]
    omega
  obtain ⟨leaves, merged, tree, rest, cost, hrun, hpop, hweights, htrace, hcost⟩ :=
    twoQueue_mergeTrace (weights.length - 1) (leaves := weights.map HuffmanWeightTree.leaf)
      (.initial (by simpa [List.pairwise_map] using hsorted) (by simpa using hnonneg)) hlen
  have hbag : tree.weights = weights := by
    rw [hweights]
    clear * -
    induction weights with
    | nil => rfl
    | cons w weights ih => simpa [← Multiset.cons_coe] using ih
  refine ⟨tree, ?_, hbag, fun competitor hcompetitor => ?_⟩
  · simp only [twoQueue?, List.length_map, hrun, hpop, Option.bind_some, Option.map_some]
  have hzero : ((weights.map HuffmanWeightTree.leaf ++ []).map HuffmanWeightTree.pathCost).sum =
      0 := by simp [Function.comp_def]
  rw [hcost, hzero, zero_add]
  exact htrace.le_pathCost competitor (by simpa [Function.comp_def] using hcompetitor)

-- Each step removes one tree from the queues and keeps the weighted leaves.
private lemma twoQueueRun?_weightedLeaves {α : Type u} (k : ℕ) :
    ∀ {leaves merged leaves' merged' : List (HuffmanTree α)},
      twoQueueRun? HuffmanTree.totalWeight .fork k leaves merged = some (leaves', merged') →
      (leaves' ++ merged').length + k = (leaves ++ merged).length ∧
        ((leaves' ++ merged').flatMap HuffmanTree.weightedLeaves).Perm
          ((leaves ++ merged).flatMap HuffmanTree.weightedLeaves) := by
  induction k with
  | zero =>
      intro leaves merged leaves' merged' h
      simp only [twoQueueRun?, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, .refl _⟩
  | succ k ih =>
      intro leaves merged leaves' merged' h
      rw [twoQueueRun?] at h
      split at h
      · contradiction
      · rename_i x leaves₁ merged₁ hx
        split at h
        · contradiction
        · rename_i y leaves₂ merged₂ hy
          have hpop := ((popLighter?_perm hy).cons x).trans (popLighter?_perm hx)
          have hlen := hpop.length_eq
          obtain ⟨hlen', hperm⟩ := ih h
          rw [← List.append_assoc] at hlen' hperm
          refine ⟨?_, hperm.trans (.trans ?_ (hpop.flatMap_right _))⟩
          · rw [List.length_append (bs := [_]), List.length_singleton] at hlen'
            simp only [List.length_cons] at hlen
            omega
          · refine ((List.perm_append_singleton _ _).flatMap_right _).trans (.of_eq ?_)
            simp only [List.flatMap_cons, HuffmanTree.weightedLeaves, List.append_assoc]

/-- **The two-queue Huffman construction is optimal.** For a nonempty list of pairs of a symbol and
a natural-number weight, with the weights in nondecreasing order, the two-queue construction returns
a tree whose weighted leaves, listed from left to right, are a permutation of the list. Its weighted
path length is at most that of every full binary tree with this property. Symbols may repeat. -/
theorem twoQueueHuffman_optimal {α : Type u} {input : List (α × ℕ)} (hne : input ≠ [])
    (hsorted : (input.map Prod.snd).Pairwise (· ≤ ·)) :
    ∃ tree, twoQueueHuffman input = some tree ∧ tree.Admissible input ∧
      ∀ competitor : HuffmanTree α, competitor.Admissible input →
        tree.weightedPathLength ≤ competitor.weightedPathLength := by
  let weights : List ℝ := input.map fun x => (x.2 : ℝ)
  have herase : (input.map fun x => HuffmanTree.leaf x.1 x.2).map HuffmanTree.eraseSymbols =
      weights.map HuffmanWeightTree.leaf := by
    simp [weights, HuffmanTree.eraseSymbols, Function.comp_def]
  have hweights : ∀ t : HuffmanTree α, t.Admissible input → t.eraseSymbols.weights = weights := by
    intro t ht
    rw [t.eraseSymbols_weights]
    exact Multiset.coe_eq_coe.mpr (ht.map fun x => (x.2 : ℝ))
  obtain ⟨erased, hrun, -, hopt⟩ := twoQueue?_weightTree_optimal (weights := weights)
    (by simpa [weights] using hne)
    (fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      exact Nat.cast_nonneg _)
    (List.pairwise_map.mpr ((List.pairwise_map.mp hsorted).imp fun h => Nat.cast_le.mpr h))
  rw [← herase, twoQueue?_map (weight' := HuffmanTree.totalWeight) (merge' := HuffmanTree.fork)
    HuffmanTree.eraseSymbols (fun x y => by
      rw [x.eraseSymbols_totalWeight, y.eraseSymbols_totalWeight, Nat.cast_le])
    fun _ _ => rfl] at hrun
  obtain ⟨tree, htree, rfl⟩ := Option.map_eq_some_iff.mp hrun
  refine ⟨tree, htree, ?_, fun competitor hcompetitor => ?_⟩
  · rw [twoQueue?, Option.bind_eq_some_iff] at htree
    obtain ⟨⟨leaves, merged⟩, hqueues, hpop⟩ := htree
    obtain ⟨⟨tree', leaves', merged'⟩, hpop', rfl⟩ := Option.map_eq_some_iff.mp hpop
    obtain ⟨hlen, hperm⟩ := twoQueueRun?_weightedLeaves _ hqueues
    dsimp only at hpop'
    have hlast := popLighter?_perm hpop'
    have hlen' := hlast.length_eq
    have hpos := List.length_pos_iff.mpr hne
    rw [List.append_nil, List.length_map] at hlen
    rw [List.length_cons] at hlen'
    have hnil : leaves' ++ merged' = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hnil] at hlast
    have hleaves : (input.map fun x => HuffmanTree.leaf x.1 x.2).flatMap
        HuffmanTree.weightedLeaves = input := by
      simp [List.flatMap_map, HuffmanTree.weightedLeaves]
    rw [List.append_nil, hleaves] at hperm
    simpa [HuffmanTree.Admissible] using
      (hlast.flatMap_right HuffmanTree.weightedLeaves).trans hperm
  · have h := hopt _ (hweights _ hcompetitor)
    rw [tree.eraseSymbols_pathCost, competitor.eraseSymbols_pathCost] at h
    exact_mod_cast h

end Cslib.Algorithms.Lean
