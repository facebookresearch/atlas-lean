/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.CartesianTree.AllMinima
public import CSLibExt.Algorithms.Lean.DataStructures.RadixTrie.Ordered
public import CSLibExt.Algorithms.Lean.DataStructures.SuffixTree

/-!
# The suffix tree as a Cartesian tree of the LCP array

Let `T` be a text whose last letter occurs nowhere else in `T` and is smaller than every other
letter. Its suffix tree is the compacted trie of its nonempty suffixes, with the children of each
node ordered by the first letters of their edges (`IsSuffixTree`). It exists and is unique
(`existsUnique_isSuffixTree`).

`IsSuffixTree.hasLetterDepths` describes it by the suffix array and the LCP array: its internal
nodes form the Cartesian tree of the LCP array in which each node holds all the minima of its range,
the letter depth of an internal node is the LCP value it holds, and its leaves are the entries of
the suffix array, in order.

## Implementation notes

The proofs use trees over the rows of the suffix array: a leaf names a row, and an internal node
names a position of the LCP array that holds one of its minima. `CoversRows` says that such a tree
is the Cartesian tree with all minima of a range, and `rowEdge` turns it into an edge of a trie,
cutting the label out of the suffix in the row of that name. `isSuffixTree_rowEdges` gives the
suffix tree from trees that cover all rows; the word-RAM construction uses it for the trees it
builds.

## References

* E. Demaine, *6.851: Advanced Data Structures*, Lecture 16 "Strings" (scribe notes), MIT,
  Section 4.2 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean

universe u v

namespace SuffixTree

/-- **Suffix tree of a text.** For a text $T$ over an alphabet with a relation $<$, a radix trie
with natural-number values is a suffix tree of $T$ when it is valid (so it is a compacted trie), it
has ordered children (at each node, the first letters of the edge labels increase), and its entries
are exactly the pairs $(T_{\ge i}, i)$ for $i < |T|$, where $T_{\ge i}$ is $T$ with its first $i$
letters removed. Only the nonempty suffixes are stored, each with its starting index. -/
structure IsSuffixTree {α : Type u} [LT α] (T : List α) (t : RadixTrie α ℕ) : Prop where
  valid : t.Valid
  ordered : t.Ordered
  mem_entries : ∀ w i, (w, i) ∈ t.entries ↔ i < T.length ∧ w = T.drop i

/-- **Shape and letter depths of a trie.** The relation between a natural number $d$, a radix trie
$t$ with natural-number values and a multiway tree $c$ of natural numbers is defined inductively. It
says that $c$ is the shape of $t$ when the root of $t$ is at letter depth $d$: either $t$ is a node
without children that stores $i$, and $c$ is the leaf holding $i$; or $t$ is a node without a value,
$c$ is a node with key $d$ and as many children as $t$, and the subtree of $t$ below each edge with
label $\ell$ is related in this way, at letter depth $d + |\ell|$, to the child of $c$ in the same
place. So each internal node of $c$ holds the letter depth of the internal node of $t$ it stands
for, and the leaves of $c$ hold the values at the leaves of $t$, in order. -/
inductive HasLetterDepths {α : Type u} :
    ℕ → RadixTrie α ℕ → CartesianTree.MultiwayTree ℕ ℕ → Prop where
  | leaf (d i : ℕ) : HasLetterDepths d (.node (some i) []) (.leaf i)
  | node (d : ℕ) (parts : List ((List α × RadixTrie α ℕ) × CartesianTree.MultiwayTree ℕ ℕ))
      (sub : ∀ p ∈ parts, HasLetterDepths (d + p.1.1.length) p.1.2 p.2) :
      HasLetterDepths d (.node none (parts.map fun p => p.1)) (.node d (parts.map fun p => p.2))

/-! ### Trees over the rows of the suffix array -/

open CartesianTree (IsAllMinima)

local notation "LCPTree" => CartesianTree.MultiwayTree ℕ ℕ

section Rows

variable (L A : ℕ → ℕ)

mutual

/-- **Rows covered by a tree.** Let $L(k)$ be a natural number for each position $k$. In a multiway
tree of natural numbers, read each leaf as the name of a row and each key as the name of a position.
The relation says that the tree covers the rows from $lo$ to $hi$, by recursion on the tree. A leaf
that names $j$ covers them when $lo = j = hi$. A node that names $j$ covers them when
$lo \le j < hi$ and its children cover them in the sense of `CoversRowsList` with separating value
$L(j)$. -/
def CoversRows : LCPTree → ℕ → ℕ → Prop
  | .leaf j, lo, hi => lo = j ∧ hi = j
  | .node j cs, lo, hi => lo ≤ j ∧ j < hi ∧ CoversRowsList (L j) cs lo hi

/-- **Rows covered by a list of trees.** Let $L(k)$ be a natural number for each position $k$, and
let $m$ be a natural number, the separating value. The relation says that a list of multiway trees
covers the rows from $lo$ to $hi$ in consecutive ranges, by recursion on the list. The empty list
covers them when $lo = hi + 1$, so that there are none. A list with first tree $c$ covers them when
there is a row $e$ with $lo \le e \le hi$ such that $c$ covers the rows from $lo$ to $e$ in the
sense of `CoversRows`, $L(k) > m$ for $lo \le k < e$, $L(e) = m$ unless $c$ is the only tree, and
the other trees cover the rows from $e + 1$ to $hi$ with separating value $m$. -/
def CoversRowsList (m : ℕ) : List LCPTree → ℕ → ℕ → Prop
  | [], lo, hi => lo = hi + 1
  | c :: cs, lo, hi => ∃ e, lo ≤ e ∧ e ≤ hi ∧ CoversRows c lo e ∧ (∀ k, lo ≤ k → k < e → m < L k) ∧
      (cs ≠ [] → L e = m) ∧ CoversRowsList m cs (e + 1) hi

end

/-- **Values between covered rows are at least the separating value.** Let $L(k)$ be a natural
number for each position $k$, and let a list of multiway trees cover the rows from $lo$ to $hi$ with
separating value $m$, in the sense of `CoversRowsList`. Then $m \le L(k)$ for every $k$ with
$lo \le k < hi$. -/
theorem CoversRowsList.le {L : ℕ → ℕ} {m : ℕ} : ∀ {cs : List LCPTree} {lo hi : ℕ},
    CoversRowsList L m cs lo hi → ∀ k, lo ≤ k → k < hi → m ≤ L k
  | [], lo, hi, h, k, hk, hk' => by simp only [CoversRowsList] at h; omega
  | c :: cs, lo, hi, h, k, hk, hk' => by
      simp only [CoversRowsList] at h
      obtain ⟨e, _, _, _, hin, hsep, hcs⟩ := h
      rcases lt_trichotomy k e with hke | rfl | hke
      · exact (hin k hk hke).le
      · refine (hsep ?_).ge
        rintro rfl
        simp only [CoversRowsList] at hcs
        omega
      · exact hcs.le k hke hk'

private theorem CoversRowsList.two_le_length {L : ℕ → ℕ} {m : ℕ} {cs : List LCPTree} {lo hi j : ℕ}
    (h : CoversRowsList L m cs lo hi) (hj : lo ≤ j) (hj' : j < hi) (hm : L j = m) :
    2 ≤ cs.length := by
  match cs, h with
  | [], h => simp only [CoversRowsList] at h; omega
  | [c], h =>
    simp only [CoversRowsList] at h
    obtain ⟨e, _, _, _, hin, -, he⟩ := h
    have := hin j hj (by omega)
    omega
  | _ :: _ :: _, _ => simp

mutual

-- Replace rows and positions by the suffix-array entries and LCP values they hold.
private def values : LCPTree → LCPTree
  | .leaf j => .leaf (A j)
  | .node j cs => .node (L j) (valuesList cs)

private def valuesList : List LCPTree → List LCPTree
  | [] => []
  | c :: cs => values c :: valuesList cs

end

private theorem length_valuesList (cs : List LCPTree) : (valuesList L A cs).length = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [valuesList, ih]

private theorem map_range'_split (f : ℕ → ℕ) {lo e hi : ℕ} (h : lo ≤ e) (h' : e < hi) :
    (List.range' lo (hi - lo)).map f =
      (List.range' lo (e - lo)).map f ++ f e :: (List.range' (e + 1) (hi - (e + 1))).map f := by
  have h1 : hi - lo = (e - lo) + ((hi - (e + 1)) + 1) := by omega
  rw [h1, ← List.range'_append_1, List.map_append, List.range'_succ, List.map_cons]
  have h2 : lo + (e - lo) = e := by omega
  rw [h2]

mutual

private theorem CoversRows.isAllMinima {L A : ℕ → ℕ} : ∀ {t : LCPTree} {lo hi : ℕ},
    CoversRows L t lo hi → IsAllMinima ((List.range' lo (hi - lo)).map L)
      ((List.range' lo (hi + 1 - lo)).map A) (values L A t)
  | .leaf j, lo, hi, h => by
      simp only [CoversRows] at h
      obtain ⟨rfl, rfl⟩ := h
      simpa [values] using IsAllMinima.leaf (A hi)
  | .node j cs, lo, hi, h => by
      simp only [CoversRows] at h
      obtain ⟨hj, hj', hcs⟩ := h
      obtain ⟨parts, h1, h2, h3, h4, h5⟩ := hcs.exists_parts (A := A)
        (by have := hcs.two_le_length hj hj' rfl; intro h; simp [h] at this)
      rw [values, ← h1, ← h4, ← h5]
      refine .node _ parts ?_ h2 h3
      have hl := congrArg List.length h1
      rw [List.length_map, length_valuesList] at hl
      rw [hl]
      exact hcs.two_le_length hj hj' rfl

private theorem CoversRowsList.exists_parts {L A : ℕ → ℕ} {m : ℕ} :
    ∀ {cs : List LCPTree} {lo hi : ℕ}, CoversRowsList L m cs lo hi → cs ≠ [] →
      ∃ parts : List (List ℕ × List ℕ × LCPTree),
        parts.map (fun p => p.2.2) = valuesList L A cs ∧
        (∀ p ∈ parts, ∀ x ∈ p.1, m < x) ∧
        (∀ p ∈ parts, IsAllMinima p.1 p.2.1 p.2.2) ∧
        [m].intercalate (parts.map fun p => p.1) = (List.range' lo (hi - lo)).map L ∧
        (parts.flatMap fun p => p.2.1) = (List.range' lo (hi + 1 - lo)).map A
  | [], _, _, _, h => absurd rfl h
  | c :: cs, lo, hi, h, _ => by
      simp only [CoversRowsList] at h
      obtain ⟨e, he, he', hc, hin, hsep, hcs⟩ := h
      have hc' := hc.isAllMinima (A := A)
      have hlt : ∀ x ∈ (List.range' lo (e - lo)).map L, m < x := by
        intro x hx
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
        rw [List.mem_range'_1] at hk
        exact hin k hk.1 (by omega)
      rcases cs with _ | ⟨c', cs⟩
      · simp only [CoversRowsList] at hcs
        obtain rfl : e = hi := by omega
        exact ⟨[(_, _, values L A c)], by simp [valuesList], by simpa only [List.mem_singleton,
          forall_eq] using hlt, by simpa only [List.mem_singleton, forall_eq] using hc',
          by simp, by simp⟩
      · obtain ⟨parts, h1, h2, h3, h4, h5⟩ := hcs.exists_parts (A := A) (by simp)
        have hehi : e < hi := by
          simp only [CoversRowsList] at hcs
          omega
        have hne : parts.map (fun p => p.1) ≠ [] := by
          intro h
          rw [List.map_eq_nil_iff] at h
          simp [h, valuesList] at h1
        refine ⟨((List.range' lo (e - lo)).map L, (List.range' lo (e + 1 - lo)).map A,
          values L A c) :: parts, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [List.map_cons, h1, valuesList]
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact hlt
          · exact h2 p hp
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact hc'
          · exact h3 p hp
        · rw [List.map_cons, List.intercalate_cons_of_ne_nil hne, h4,
            map_range'_split L he hehi, hsep (by simp)]
          simp
        · rw [List.flatMap_cons, h5]
          have h6 : hi + 1 - lo = (e + 1 - lo) + (hi + 1 - (e + 1)) := by omega
          rw [h6, ← List.range'_append_1, List.map_append]
          have h7 : lo + (e + 1 - lo) = e + 1 := by omega
          rw [h7]

end

-- A range whose smallest value is `m` splits into ranges between the positions of `m`.
private theorem exists_coversList {L : ℕ → ℕ} {m lo₀ hi j : ℕ}
    (hsub : ∀ lo e, lo₀ ≤ lo → lo ≤ e → e ≤ hi → e - lo < hi - lo₀ → ∃ t, CoversRows L t lo e)
    (hm : ∀ k, lo₀ ≤ k → k < hi → m ≤ L k) (hj : lo₀ ≤ j) (hj' : j < hi) (hjm : L j = m) :
    ∀ (len lo : ℕ), lo₀ ≤ lo → hi = lo + len → ∃ cs, CoversRowsList L m cs lo hi := by
  classical
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro lo hlo hlen
    by_cases h : ∃ e, lo ≤ e ∧ e < hi ∧ L e = m
    · obtain ⟨h1, h2, h3⟩ := Nat.find_spec h
      have h4 : ∀ k, lo ≤ k → k < Nat.find h → m < L k := fun k hk hk' =>
        lt_of_le_of_ne (hm k (by omega) (by omega)) fun h5 =>
          Nat.find_min h hk' ⟨hk, by omega, h5.symm⟩
      generalize Nat.find h = e at h1 h2 h3 h4
      obtain ⟨c, hc⟩ := hsub lo e hlo h1 h2.le (by omega)
      obtain ⟨cs, hcs⟩ := ih (hi - (e + 1)) (by omega) (e + 1) (by omega) (by omega)
      refine ⟨c :: cs, ?_⟩
      simp only [CoversRowsList]
      exact ⟨e, h1, h2.le, hc, h4, fun _ => h3, hcs⟩
    · have hne : lo ≠ lo₀ := fun h1 => h ⟨j, by omega, hj', hjm⟩
      obtain ⟨c, hc⟩ := hsub lo hi hlo (by omega) le_rfl (by omega)
      refine ⟨[c], ?_⟩
      simp only [CoversRowsList]
      exact ⟨hi, by omega, le_rfl, hc, fun k hk hk' => lt_of_le_of_ne (hm k (by omega) hk')
        fun h1 => h ⟨k, hk, hk', h1.symm⟩, fun h1 => absurd rfl h1, rfl⟩

private theorem exists_covers (L : ℕ → ℕ) : ∀ (len lo hi : ℕ), hi = lo + len →
    ∃ t, CoversRows L t lo hi := by
  classical
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro lo hi hlen
    rcases Nat.eq_zero_or_pos len with rfl | hpos
    · exact ⟨.leaf lo, by simp only [CoversRows]; exact ⟨trivial, hlen⟩⟩
    · have h : ∃ m j, lo ≤ j ∧ j < hi ∧ L j = m := ⟨_, lo, le_rfl, by omega, rfl⟩
      obtain ⟨j, hj, hj', hjm⟩ := Nat.find_spec h
      have hm : ∀ k, lo ≤ k → k < hi → Nat.find h ≤ L k := fun k hk hk' =>
        Nat.find_min' h ⟨k, hk, hk', rfl⟩
      obtain ⟨cs, hcs⟩ := exists_coversList (fun lo' e _ h2 _ h4 => ih (e - lo') (by omega) lo' e
        (by omega)) hm hj hj' hjm len lo le_rfl hlen
      exact ⟨.node j cs, by simp only [CoversRows]; exact ⟨hj, hj', hjm ▸ hcs⟩⟩

private theorem exists_coversList_zero (L : ℕ → ℕ) (hi : ℕ) : ∃ cs, CoversRowsList L 0 cs 0 hi := by
  by_cases h : ∃ j, j < hi ∧ L j = 0
  · obtain ⟨j, hj, hj0⟩ := h
    exact exists_coversList (fun lo e _ h2 _ _ => exists_covers L (e - lo) lo e (by omega))
      (fun _ _ _ => Nat.zero_le _) (Nat.zero_le j) hj hj0 hi 0 le_rfl (by omega)
  · obtain ⟨c, hc⟩ := exists_covers L hi 0 hi (by omega)
    refine ⟨[c], ?_⟩
    simp only [CoversRowsList]
    exact ⟨hi, Nat.zero_le _, le_rfl, hc,
      fun k _ hk => Nat.pos_of_ne_zero fun h1 => h ⟨k, hk, h1⟩, fun h1 => absurd rfl h1, rfl⟩

end Rows

/-! ### The trie of a tree over the rows -/

section Trie

variable {α : Type u} (S : ℕ → List α) (L A : ℕ → ℕ)

mutual

/-- **Trie edge of a tree over rows.** For each row $j$ let $S(j)$ be a list over an alphabet and
let $L(j)$ and $A(j)$ be natural numbers. For a letter depth $d$ and a multiway tree of natural
numbers, this is a pair of a label and a radix trie, by recursion on the tree. For a leaf that names
$j$, the label is $S(j)$ without its first $d$ letters, and the trie is a node without children that
stores $A(j)$. For a node that names $j$, the label is the list of the first $L(j)$ letters of
$S(j)$ without the first $d$ of them, and the trie is a node without a value whose child edges are
those that `rowEdges` gives for the children of the node at letter depth $L(j)$. -/
def rowEdge (d : ℕ) : LCPTree → List α × RadixTrie α ℕ
  | .leaf j => ((S j).drop d, .node (some (A j)) [])
  | .node j cs => (((S j).take (L j)).drop d, .node none (rowEdges (L j) cs))

/-- **Trie edges of a list of trees over rows.** For each row $j$ let $S(j)$ be a list over an
alphabet and let $L(j)$ and $A(j)$ be natural numbers. For a letter depth $d$ and a list of multiway
trees of natural numbers, this is the list of the edges that `rowEdge` gives for the trees at letter
depth $d$, in the same order. -/
def rowEdges (d : ℕ) : List LCPTree → List (List α × RadixTrie α ℕ)
  | [] => []
  | c :: cs => rowEdge d c :: rowEdges d cs

end

mutual

private theorem CoversRows.hasLetterDepths {S : ℕ → List α} {L A : ℕ → ℕ} :
    ∀ {t : LCPTree} {d lo hi : ℕ}, CoversRows L t lo hi → (∀ k, lo ≤ k → k < hi → d ≤ L k) →
      (∀ k, lo ≤ k → k < hi → L k ≤ (S k).length) →
      HasLetterDepths (d + (rowEdge S L A d t).1.length) (rowEdge S L A d t).2 (values L A t)
  | .leaf j, d, lo, hi, _, _, _ => by
      simp only [rowEdge, values]
      exact .leaf _ _
  | .node j cs, d, lo, hi, h, hd, hS => by
      simp only [CoversRows] at h
      obtain ⟨hj, hj', hcs⟩ := h
      obtain ⟨parts, h1, h2, h3⟩ := hcs.hasLetterDepths_parts (A := A) hS
      have h4 : d + (rowEdge S L A d (.node j cs)).1.length = L j := by
        have := hd j hj hj'
        have := hS j hj hj'
        simp only [rowEdge, List.length_drop, List.length_take]
        omega
      rw [h4]
      simp only [rowEdge, values, ← h1, ← h2]
      exact .node _ parts h3

private theorem CoversRowsList.hasLetterDepths_parts {S : ℕ → List α} {L A : ℕ → ℕ} {m : ℕ} :
    ∀ {cs : List LCPTree} {lo hi : ℕ}, CoversRowsList L m cs lo hi →
      (∀ k, lo ≤ k → k < hi → L k ≤ (S k).length) →
      ∃ parts : List ((List α × RadixTrie α ℕ) × LCPTree),
        parts.map (fun p => p.1) = rowEdges S L A m cs ∧
        parts.map (fun p => p.2) = valuesList L A cs ∧
        ∀ p ∈ parts, HasLetterDepths (m + p.1.1.length) p.1.2 p.2
  | [], _, _, _, _ => ⟨[], rfl, rfl, by simp⟩
  | c :: cs, lo, hi, h, hS => by
      simp only [CoversRowsList] at h
      obtain ⟨e, he, he', hc, hin, hsep, hcs⟩ := h
      obtain ⟨parts, h1, h2, h3⟩ := hcs.hasLetterDepths_parts (A := A)
        (fun k hk hk' => hS k (by omega) hk')
      have h4 := hc.hasLetterDepths (S := S) (A := A) (d := m) (fun k hk hk' => (hin k hk hk').le)
        (fun k hk hk' => hS k hk (by omega))
      refine ⟨(rowEdge S L A m c, values L A c) :: parts, by simp [rowEdges, h1],
        by simp [valuesList, h2], ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact h4
      · exact h3 p hp

end

private theorem head?_eq_of_eq_append {l e r : List α} (h : l = e ++ r) (he : e ≠ []) :
    e.head? = l.head? := by
  rw [h, List.head?_append_of_ne_nil _ he]

private theorem length_edges : ∀ (cs : List LCPTree) (d : ℕ),
    (rowEdges S L A d cs).length = cs.length
  | [], _ => rfl
  | c :: cs, d => by simp [rowEdges, length_edges cs d]

variable [LinearOrder α]

-- Consecutive rows `k` and `k + 1` share their first `L k` letters and then differ.
private def Sorted (n : ℕ) : Prop :=
  ∀ k, k + 1 < n → ∃ (u x y : List α) (a b : α),
    S k = u ++ a :: x ∧ S (k + 1) = u ++ b :: y ∧ u.length = L k ∧ a < b

variable {S L A} {n : ℕ}

private theorem Sorted.lt_length (hs : Sorted S L n) {k : ℕ} (hk : k + 1 < n) :
    L k < (S k).length ∧ L k < (S (k + 1)).length := by
  obtain ⟨u, x, y, a, b, h1, h2, h3, -⟩ := hs k hk
  simp only [h1, h2, List.length_append, List.length_cons]
  omega

-- All rows of a range share their first `m` letters when no LCP value in the range is below `m`.
private theorem Sorted.take_eq (hs : Sorted S L n) {m lo hi : ℕ} (hhi : hi < n)
    (hm : ∀ k, lo ≤ k → k < hi → m ≤ L k) {k : ℕ} (hk : lo ≤ k) (hk' : k ≤ hi) :
    (S k).take m = (S lo).take m := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [← ih (by omega)]
    obtain ⟨u, x, y, a, b, h1, h2, h3, -⟩ := hs k (by omega)
    have := hm k hk (by omega)
    rw [h1, h2, List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]

-- The letters at depth `m` of two consecutive rows with LCP value at least `m`.
private theorem Sorted.head_step (hs : Sorted S L n) {m k : ℕ} (hk : k + 1 < n) (hm : m ≤ L k) :
    ∃ a b, ((S k).drop m).head? = some a ∧ ((S (k + 1)).drop m).head? = some b ∧ a ≤ b ∧
      (L k = m → a < b) := by
  obtain ⟨u, x, y, a, b, h1, h2, h3, h4⟩ := hs k hk
  rw [h1, h2]
  rcases hm.eq_or_lt with rfl | hm
  · refine ⟨a, b, ?_, ?_, h4.le, fun _ => h4⟩ <;> rw [← h3, List.drop_left] <;> rfl
  · have hmu : m < u.length := by omega
    refine ⟨u[m], u[m], ?_, ?_, le_rfl, fun h => by omega⟩ <;>
      rw [List.drop_append_of_le_length hmu.le, List.drop_eq_getElem_cons hmu] <;> rfl

-- The letters at depth `m` do not decrease along a range whose LCP values are at least `m`.
private theorem Sorted.head_le (hs : Sorted S L n) {m lo hi : ℕ} (hhi : hi < n) (hlo : lo ≤ hi)
    (hm : ∀ k, lo ≤ k → k < hi → m ≤ L k) {a b : α} (ha : ((S lo).drop m).head? = some a)
    (hb : ((S hi).drop m).head? = some b) : a ≤ b := by
  induction hi, hlo using Nat.le_induction generalizing b with
  | base => rw [ha] at hb; exact (Option.some.inj hb).le
  | succ k hk ih =>
    obtain ⟨c, c', h1, h2, h3, -⟩ := hs.head_step hhi (hm k hk (by omega))
    rw [hb] at h2
    obtain rfl := Option.some.inj h2
    exact (ih (by omega) (fun j hj hj' => hm j hj (by omega)) h1).trans h3

private theorem nodup_heads {es : List (List α × RadixTrie α ℕ)}
    (h : es.Pairwise fun e f => ∀ a ∈ e.1.head?, ∀ b ∈ f.1.head?, a < b)
    (hne : ∀ e ∈ es, e.1 ≠ []) : (es.map fun e => e.1.head?).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  refine (List.pairwise_iff_forall_sublist.mpr fun {e f} hef heq => ?_)
  have he := hne e (hef.subset (by simp))
  have := List.pairwise_iff_forall_sublist.mp h hef
  obtain ⟨a, x, hx⟩ := List.exists_cons_of_ne_nil he
  have ha : e.1.head? = some a := by rw [hx]; rfl
  exact lt_irrefl a (this a ha a (heq ▸ ha))

mutual

private theorem CoversRows.edge_spec (hs : Sorted S L n) : ∀ {t : LCPTree} {d lo hi : ℕ},
    CoversRows L t lo hi → hi < n → (∀ k, lo ≤ k → k < hi → d < L k) →
    (∀ k, lo ≤ k → k ≤ hi → d < (S k).length) →
      ((rowEdge S L A d t).1 ≠ [] ∧ (rowEdge S L A d t).2.Valid ∧
        (rowEdge S L A d t).2.RootCompact ∧ (rowEdge S L A d t).2.Ordered) ∧
      (∀ k, lo ≤ k → k ≤ hi → ∃ r, (S k).drop d = (rowEdge S L A d t).1 ++ r) ∧
      ∀ w i, (w, i) ∈ (rowEdge S L A d t).2.entries ↔
        ∃ k, lo ≤ k ∧ k ≤ hi ∧ i = A k ∧ (S k).drop d = (rowEdge S L A d t).1 ++ w
  | .leaf j, d, lo, hi, h, hhi, hd, hS => by
      simp only [CoversRows] at h
      obtain ⟨rfl, rfl⟩ := h
      have hne : (S hi).drop d ≠ [] := by
        have := hS hi le_rfl le_rfl
        rw [Ne, List.drop_eq_nil_iff]
        omega
      simp only [rowEdge]
      refine ⟨⟨hne, .node (by simp) (by simp) (by simp) (by simp), Or.inl (by simp),
        .node .nil (by simp)⟩, ?_, ?_⟩
      · intro k hk hk'
        obtain rfl : k = hi := by omega
        exact ⟨[], by simp⟩
      · intro w i
        simp only [RadixTrie.mem_entries_node_iff, List.not_mem_nil, false_and, exists_false,
          or_false, Option.some.injEq]
        constructor
        · rintro ⟨rfl, rfl⟩
          exact ⟨hi, le_rfl, le_rfl, rfl, by simp⟩
        · rintro ⟨k, hk, hk', rfl, h⟩
          obtain rfl : k = hi := by omega
          exact ⟨List.self_eq_append_right.mp h, rfl⟩
  | .node j cs, d, lo, hi, h, hhi, hd, hS => by
      simp only [CoversRows] at h
      obtain ⟨hj, hj', hcs⟩ := h
      have hm := hcs.le
      have hlen : ∀ k, lo ≤ k → k ≤ hi → L j < (S k).length := by
        intro k hk hk'
        rcases hk'.lt_or_eq with hk' | rfl
        · exact (hm k hk hk').trans_lt (hs.lt_length (by omega)).1
        · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          exact (hm k (by omega) (by omega)).trans_lt (hs.lt_length (by omega)).2
      obtain ⟨h1, h2, h3, h4⟩ := hcs.edges_spec hs hhi hlen
      have hdj := hd j hj hj'
      have hdrop : ∀ k, lo ≤ k → k ≤ hi →
          (S k).drop d = ((S j).take (L j)).drop d ++ (S k).drop (L j) := by
        intro k hk hk'
        rw [hs.take_eq hhi hm hj hj'.le, ← hs.take_eq hhi hm hk hk']
        conv_lhs => rw [← List.take_append_drop (L j) (S k)]
        exact List.drop_append_of_le_length (by
          have := hlen k hk hk'
          rw [List.length_take]
          omega)
      simp only [rowEdge]
      refine ⟨⟨?_, ?_, Or.inr ?_, .node h2 fun e he => (h1 e he).2.2.2⟩, ?_, ?_⟩
      · have := hlen j hj hj'.le
        rw [Ne, List.drop_eq_nil_iff, List.length_take]
        omega
      · refine .node (fun e he => (h1 e he).1) ?_ (fun e he => (h1 e he).2.1)
          (fun e he => (h1 e he).2.2.1)
        exact nodup_heads h2 (fun e he => (h1 e he).1)
      · rw [length_edges]
        exact hcs.two_le_length hj hj' rfl
      · exact fun k hk hk' => ⟨_, hdrop k hk hk'⟩
      · intro w i
        simp only [RadixTrie.mem_entries_node_iff, reduceCtorEq, and_false, false_or]
        have h5 := h4 w i
        simp only [Prod.exists] at h5
        constructor
        · rintro ⟨l, c, ks, hc, hks, hw⟩
          obtain ⟨k, hk, hk', hi', hw'⟩ := h5.mp ⟨l, c, hc, ks, hks, hw⟩
          exact ⟨k, hk, hk', hi', by rw [hdrop k hk hk', hw']⟩
        · rintro ⟨k, hk, hk', hi', hw⟩
          rw [hdrop k hk hk'] at hw
          obtain ⟨l, c, hc, ks, hks, hw'⟩ := h5.mpr ⟨k, hk, hk', hi', List.append_cancel_left hw⟩
          exact ⟨l, c, ks, hc, hks, hw'⟩

private theorem CoversRowsList.edges_spec (hs : Sorted S L n) {m : ℕ} :
    ∀ {cs : List LCPTree} {lo hi : ℕ}, CoversRowsList L m cs lo hi → hi < n →
      (∀ k, lo ≤ k → k ≤ hi → m < (S k).length) →
      (∀ e ∈ rowEdges S L A m cs, e.1 ≠ [] ∧ e.2.Valid ∧ e.2.RootCompact ∧ e.2.Ordered) ∧
      ((rowEdges S L A m cs).Pairwise fun e f => ∀ a ∈ e.1.head?, ∀ b ∈ f.1.head?, a < b) ∧
      (∀ e ∈ rowEdges S L A m cs, ∃ k r, lo ≤ k ∧ k ≤ hi ∧ (S k).drop m = e.1 ++ r) ∧
      ∀ w i, (∃ e ∈ rowEdges S L A m cs, ∃ ks, (ks, i) ∈ e.2.entries ∧ w = e.1 ++ ks) ↔
        ∃ k, lo ≤ k ∧ k ≤ hi ∧ i = A k ∧ (S k).drop m = w
  | [], lo, hi, h, _, _ => by
      simp only [CoversRowsList] at h
      simp only [rowEdges, List.not_mem_nil, false_and, exists_false, false_iff, not_exists,
        not_and]
      exact ⟨by simp, .nil, by simp, fun _ _ k hk hk' => by omega⟩
  | c :: cs, lo, hi, h, hhi, hS => by
      have hle := h.le
      simp only [CoversRowsList] at h
      obtain ⟨e, he, he', hc, hin, hsep, hcs⟩ := h
      obtain ⟨h1, h2, h3⟩ := hc.edge_spec hs (by omega) hin
        (fun k hk hk' => hS k hk (by omega))
      obtain ⟨g1, g2, g3, g4⟩ := hcs.edges_spec hs hhi (fun k hk hk' => hS k (by omega) hk')
      simp only [rowEdges]
      refine ⟨?_, List.pairwise_cons.mpr ⟨?_, g2⟩, ?_, ?_⟩
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · exact h1
        · exact g1 f hf
      · intro f hf a ha b hb
        obtain ⟨k, r, hk, hk', hr⟩ := g3 f hf
        obtain ⟨r', hr'⟩ := h2 e he le_rfl
        rw [head?_eq_of_eq_append hr' h1.1] at ha
        rw [head?_eq_of_eq_append hr (g1 f hf).1] at hb
        have hcne : cs ≠ [] := by rintro rfl; simp [rowEdges] at hf
        obtain ⟨a', b', ha', hb', -, hlt⟩ := hs.head_step (k := e) (by omega) (hsep hcne).ge
        rw [Option.mem_def, ha'] at ha
        obtain rfl := Option.some.inj ha
        exact (hlt (hsep hcne)).trans_le
          (hs.head_le (by omega) hk (fun j hj hj' => hle j (by omega) (by omega)) hb' hb)
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · obtain ⟨r, hr⟩ := h2 lo le_rfl he
          exact ⟨lo, r, le_rfl, by omega, hr⟩
        · obtain ⟨k, r, hk, hk', hr⟩ := g3 f hf
          exact ⟨k, r, by omega, hk', hr⟩
      · intro w i
        rw [List.exists_mem_cons_iff, g4]
        constructor
        · rintro (⟨ks, hks, rfl⟩ | ⟨k, hk, hk', hi', hw⟩)
          · obtain ⟨k, hk, hk', hi', hw⟩ := (h3 ks i).mp hks
            exact ⟨k, hk, by omega, hi', hw⟩
          · exact ⟨k, by omega, hk', hi', hw⟩
        · rintro ⟨k, hk, hk', hi', hw⟩
          rcases Nat.lt_or_ge e k with hek | hek
          · exact Or.inr ⟨k, hek, hk', hi', hw⟩
          · obtain ⟨r, hr⟩ := h2 k hk hek
            exact Or.inl ⟨r, (h3 r i).mpr ⟨k, hk, hek, hi', hr⟩, by rw [← hw, hr]⟩

end

end Trie

/-! ### The rows of the suffix array of a text -/

section Text

variable {α : Type u} [LinearOrder α]

private theorem exists_split_of_lt : ∀ {x y : List α}, x < y → ¬ x <+: y →
    ∃ (u x' y' : List α) (a b : α), x = u ++ a :: x' ∧ y = u ++ b :: y' ∧
      u.length = SuffixArray.lcp x y ∧ a < b
  | [], y, _, h => absurd (List.nil_prefix) h
  | a :: x, [], h, _ => absurd h (List.not_lt_nil _)
  | a :: x, b :: y, h, h' => by
      rcases List.cons_lt_cons_iff.mp h with hab | ⟨rfl, hxy⟩
      · exact ⟨[], x, y, a, b, rfl, rfl, by simp [SuffixArray.lcp, hab.ne], hab⟩
      · obtain ⟨u, x', y', c, d, h1, h2, h3, h4⟩ := exists_split_of_lt hxy
          (fun h => h' (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
        exact ⟨a :: u, x', y', c, d, by rw [h1]; rfl, by rw [h2]; rfl,
          by simp [SuffixArray.lcp, h3], h4⟩

variable {T x : List α} {a : α}

-- No suffix is a proper prefix of another when the last letter occurs only once.
private theorem eq_of_drop_isPrefix (hT : T = x ++ [a]) (ha : ∀ b ∈ x, a < b) {i j : ℕ}
    (hi : i < T.length) (hj : j < T.length) (h : T.drop i <+: T.drop j) : i = j := by
  subst hT
  simp only [List.length_append, List.length_singleton] at hi hj
  rw [List.drop_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)] at h
  have h1 := h.length_le
  simp only [List.length_append, List.length_drop, List.length_singleton] at h1
  by_contra hne
  have h2 := h.getElem (i := x.length - i) (by simp)
  rw [List.getElem_append_right (by simp), List.getElem_append_left (by simp; omega)] at h2
  simp only [List.length_drop, Nat.sub_self, List.getElem_cons_zero, List.getElem_drop] at h2
  exact lt_irrefl a (ha a (h2 ▸ List.getElem_mem _))

-- The suffix in row `k` of the suffix array, the row's starting index, and the LCP value of the
-- rows `k` and `k + 1`.
private def rowIndex (T : List α) (k : ℕ) : ℕ := (SuffixArray.suffixArray T).getD k 0
private def rowSuffix (T : List α) (k : ℕ) : List α := T.drop (rowIndex T k)
private def rowLCP (T : List α) (k : ℕ) : ℕ := (SuffixArray.lcpArray T).getD k 0

private theorem rowIndex_lt {k : ℕ} (hk : k < T.length) : rowIndex T k < T.length := by
  have hk' : k < (SuffixArray.suffixArray T).length := by rwa [SuffixArray.suffixArray_length]
  rw [rowIndex, ← List.getElem_eq_getD (h := hk') 0]
  exact SuffixArray.mem_suffixArray_iff.mp (List.getElem_mem hk')

private theorem sorted_rows (hT : T = x ++ [a]) (ha : ∀ b ∈ x, a < b) :
    Sorted (rowSuffix T) (rowLCP T) T.length := by
  intro k hk
  have h1 : k < (SuffixArray.suffixArray T).length := by rw [SuffixArray.suffixArray_length]; omega
  have h2 : k + 1 < (SuffixArray.suffixArray T).length := by rwa [SuffixArray.suffixArray_length]
  have hne : rowIndex T k ≠ rowIndex T (k + 1) := by
    rw [rowIndex, rowIndex, ← List.getElem_eq_getD (h := h1) 0, ← List.getElem_eq_getD (h := h2) 0]
    intro h
    have := (SuffixArray.suffixArray_nodup T).getElem_inj_iff.mp h
    omega
  have hle : rowSuffix T k ≤ rowSuffix T (k + 1) := by
    have hp := List.pairwise_map.mp (SuffixArray.pairwise_suffix_suffixArray T)
    have := List.pairwise_iff_getElem.mp hp k (k + 1) h1 h2 (by omega)
    rwa [List.getElem_eq_getD 0, List.getElem_eq_getD 0] at this
  have hpre : ¬ rowSuffix T k <+: rowSuffix T (k + 1) := fun h =>
    hne (eq_of_drop_isPrefix hT ha (rowIndex_lt (by omega)) (rowIndex_lt hk) h)
  have hlt : rowSuffix T k < rowSuffix T (k + 1) :=
    lt_of_le_of_ne hle fun h => hpre (h ▸ List.prefix_rfl)
  obtain ⟨u, x', y', c, d, e1, e2, e3, e4⟩ := exists_split_of_lt hlt hpre
  refine ⟨u, x', y', c, d, e1, e2, ?_, e4⟩
  rw [e3, rowLCP, SuffixArray.lcpArray, SuffixArray.getD_adjLcp_eq_lcp _ _ _ h2]
  rfl

private theorem map_getD_range' (l : List ℕ) :
    (List.range' 0 l.length).map (fun k => l.getD k 0) = l := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [h2]

-- Some LCP value is zero when the text has at least two letters.
private theorem exists_rowLCP_eq_zero (hT : T = x ++ [a]) (ha : ∀ b ∈ x, a < b)
    (h2 : 2 ≤ T.length) : ∃ j, j < T.length - 1 ∧ rowLCP T j = 0 := by
  by_contra! h
  have hs := sorted_rows hT ha
  have row : ∀ p < T.length, (T.drop p).take 1 = (rowSuffix T 0).take 1 := by
    intro p hp
    obtain ⟨r, hr, rfl⟩ := SuffixArray.exists_getD_suffixArray_eq hp
    exact hs.take_eq (lo := 0) (hi := T.length - 1) (by omega)
      (fun k _ hk => Nat.one_le_iff_ne_zero.mpr (h k hk)) (Nat.zero_le r) (by omega)
  have h1 := (row 0 (by omega)).trans (row (T.length - 1) (by omega)).symm
  subst hT
  rcases x with _ | ⟨b, x⟩
  · simp at h2
  · simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel,
      List.drop_left] at h1
    have h3 : b = a := by simpa using h1
    exact (ha b (by simp)).ne' h3

-- The trie over the ranges below the root is the suffix tree. The root holds all zeros of the LCP
-- array when there are any; a one-letter text has none, and its root has one child.
private theorem isSuffixTree_of_coversList (hT : T = x ++ [a]) (ha : ∀ b ∈ x, a < b)
    {cs : List LCPTree} (h : CoversRowsList (rowLCP T) 0 cs 0 (T.length - 1)) :
    IsSuffixTree T (.node none (rowEdges (rowSuffix T) (rowLCP T) (rowIndex T) 0 cs)) ∧
      HasLetterDepths 0 (.node none (rowEdges (rowSuffix T) (rowLCP T) (rowIndex T) 0 cs))
        (.node 0 (valuesList (rowLCP T) (rowIndex T) cs)) ∧
      (2 ≤ T.length → IsAllMinima (SuffixArray.lcpArray T) (SuffixArray.suffixArray T)
        (.node 0 (valuesList (rowLCP T) (rowIndex T) cs))) ∧
      (T.length = 1 → ∃ c, valuesList (rowLCP T) (rowIndex T) cs = [c] ∧
        IsAllMinima (SuffixArray.lcpArray T) (SuffixArray.suffixArray T) c) := by
  have hs := sorted_rows hT ha
  have hpos : 0 < T.length := by rw [hT]; simp
  have e1 : (List.range' 0 (T.length - 1 - 0)).map (rowLCP T) = SuffixArray.lcpArray T := by
    rw [Nat.sub_zero, ← SuffixArray.lcpArray_length]
    exact map_getD_range' _
  have e2 : (List.range' 0 (T.length - 1 + 1 - 0)).map (rowIndex T) =
      SuffixArray.suffixArray T := by
    rw [Nat.sub_zero, Nat.sub_add_cancel hpos, ← SuffixArray.suffixArray_length T]
    exact map_getD_range' _
  obtain ⟨h1, h2, -, h4⟩ := h.edges_spec (A := rowIndex T) hs (by omega) (fun k _ hk => by
    rw [rowSuffix, List.length_drop]
    have := rowIndex_lt (T := T) (k := k) (by omega)
    omega)
  refine ⟨⟨.node (fun e he => (h1 e he).1) (nodup_heads h2 fun e he => (h1 e he).1)
    (fun e he => (h1 e he).2.1) (fun e he => (h1 e he).2.2.1),
    .node h2 fun e he => (h1 e he).2.2.2, fun w i => ?_⟩, ?_, fun hlen => ?_, fun hlen => ?_⟩
  · have h5 := h4 w i
    simp only [Prod.exists] at h5
    simp only [RadixTrie.mem_entries_node_iff, reduceCtorEq, and_false, false_or]
    constructor
    · rintro ⟨l, c, ks, hc, hks, hw⟩
      obtain ⟨k, -, hk, rfl, rfl⟩ := h5.mp ⟨l, c, hc, ks, hks, hw⟩
      exact ⟨rowIndex_lt (by omega), rfl⟩
    · rintro ⟨hi, rfl⟩
      obtain ⟨r, hr, rfl⟩ := SuffixArray.exists_getD_suffixArray_eq hi
      obtain ⟨l, c, hc, ks, hks, hw⟩ := h5.mpr ⟨r, Nat.zero_le _, by omega, rfl, rfl⟩
      exact ⟨l, c, ks, hc, hks, hw⟩
  · obtain ⟨parts, g1, g2, g3⟩ := h.hasLetterDepths_parts (S := rowSuffix T) (A := rowIndex T)
      (fun k _ hk => (hs.lt_length (by omega)).1.le)
    rw [← g1, ← g2]
    exact .node 0 parts g3
  · obtain ⟨j, hj, hj0⟩ := exists_rowLCP_eq_zero hT ha hlen
    have hcs := h.two_le_length (Nat.zero_le j) hj hj0
    obtain ⟨parts, g1, g2, g3, g4, g5⟩ := h.exists_parts (A := rowIndex T)
      (by rintro rfl; simp at hcs)
    rw [← g1, ← e1, ← e2, ← g4, ← g5]
    refine .node 0 parts ?_ g2 g3
    have := congrArg List.length g1
    rw [List.length_map, length_valuesList] at this
    omega
  · rcases cs with _ | ⟨c, cs⟩
    · simp only [CoversRowsList] at h
      omega
    · simp only [CoversRowsList] at h
      obtain ⟨e, -, he, hc, -, -, hcs⟩ := h
      obtain rfl : e = T.length - 1 := by omega
      have hc' := hc.isAllMinima (A := rowIndex T)
      rw [e1, e2] at hc'
      rcases cs with _ | ⟨c', cs⟩
      · exact ⟨_, by simp only [valuesList], hc'⟩
      · simp only [CoversRowsList] at hcs
        omega

/-- **Suffix tree from trees that cover the rows of the suffix array.** Let $T = x a$ be a text over
a linearly ordered alphabet whose last letter $a$ is smaller than every letter of $x$. For each row
$k$ let $A(k)$ be entry $k$ of the suffix array of $T$, let $S(k)$ be $T$ with its first $A(k)$
letters removed, and let $L(k)$ be entry $k$ of the LCP array of $T$, where missing entries are $0$.
If a list of multiway trees covers the rows from $0$ to $|T| - 1$ with separating value $0$, in the
sense of `CoversRowsList` for the values $L$, then the trie whose root stores no value and has the
edges that `rowEdges` gives for these trees at letter depth $0$ is a suffix tree of $T$. -/
theorem isSuffixTree_rowEdges (hT : T = x ++ [a]) (ha : ∀ b ∈ x, a < b)
    {cs : List (CartesianTree.MultiwayTree ℕ ℕ)}
    (h : CoversRowsList (fun k => (SuffixArray.lcpArray T).getD k 0) 0 cs 0 (T.length - 1)) :
    IsSuffixTree T (.node none (rowEdges (fun k => T.drop ((SuffixArray.suffixArray T).getD k 0))
      (fun k => (SuffixArray.lcpArray T).getD k 0) (fun k => (SuffixArray.suffixArray T).getD k 0)
      0 cs)) :=
  (isSuffixTree_of_coversList hT ha h).1

-- A text over a linearly ordered alphabet has at most one suffix tree.
theorem IsSuffixTree.unique {t t' : RadixTrie α ℕ} (h : IsSuffixTree T t)
    (h' : IsSuffixTree T t') : t = t' :=
  h.valid.eq_of_mem_entries_iff h'.valid h.ordered h'.ordered fun w i =>
    (h.mem_entries w i).trans (h'.mem_entries w i).symm

/-- **The suffix tree exists and is unique.** Let $T = x a$ be a text over a linearly ordered
alphabet whose last letter $a$ is smaller than every letter of $x$, so that $a$ occurs only once in
$T$. Then there is exactly one suffix tree of $T$. -/
theorem existsUnique_isSuffixTree (hT : T = x ++ [a]) (ha : ∀ b ∈ x, a < b) :
    ∃! t, IsSuffixTree T t := by
  obtain ⟨cs, hcs⟩ := exists_coversList_zero (rowLCP T) (T.length - 1)
  exact ⟨_, (isSuffixTree_of_coversList hT ha hcs).1,
    fun _ h => h.unique (isSuffixTree_of_coversList hT ha hcs).1⟩

/-- **The suffix tree is the Cartesian tree of the LCP array.** Let $T = x a$ be a text over a
linearly ordered alphabet whose last letter $a$ is smaller than every letter of $x$, let $t$ be a
suffix tree of $T$, and let $c$ be the Cartesian tree of the LCP array of $T$ in which each node
holds all the minima of its range, with the entries of the suffix array of $T$ as leaves.

If $|T| \ge 2$, then $c$ is the shape of $t$ with its letter depths: the internal nodes of $t$ are
those of $c$, the letter depth of each is the LCP value it holds, and the leaves of $t$ store the
entries of the suffix array, in order.

If $|T| = 1$, the LCP array is empty and $c$ is a single leaf; then the root of $t$, at letter depth
$0$, has the leaf $c$ as its only child.

Source: E. Demaine, *6.851: Advanced Data Structures*, Lecture 16 "Strings" (scribe notes), MIT,
Section 4.2 and Section 4.2.2 (not read; unverified). The one-letter case is derived here. -/
theorem IsSuffixTree.hasLetterDepths {t : RadixTrie α ℕ} (h : IsSuffixTree T t)
    (hT : T = x ++ [a]) (ha : ∀ b ∈ x, a < b) :
    (2 ≤ T.length → HasLetterDepths 0 t (CartesianTree.buildAllMinima (SuffixArray.lcpArray T)
      (SuffixArray.suffixArray T))) ∧
    (T.length = 1 → HasLetterDepths 0 t (.node 0 [CartesianTree.buildAllMinima
      (SuffixArray.lcpArray T) (SuffixArray.suffixArray T)])) := by
  obtain ⟨cs, hcs⟩ := exists_coversList_zero (rowLCP T) (T.length - 1)
  obtain ⟨h1, h2, h3, h4⟩ := isSuffixTree_of_coversList hT ha hcs
  rw [h.unique h1]
  refine ⟨fun hlen => ?_, fun hlen => ?_⟩
  · rw [← (CartesianTree.isAllMinima_iff.mp (h3 hlen)).2]
    exact h2
  · obtain ⟨c, hc, hc'⟩ := h4 hlen
    rw [← (CartesianTree.isAllMinima_iff.mp hc').2, ← hc]
    exact h2

end Text

/-- **Entries of the suffix tree of a terminated string.** Let $s$ be a list over a type $\alpha$
with decidable equality, let $\mathrm{Option}\,\alpha$ have a relation $<$, and let $t$ be a suffix
tree of the terminated string of $s$ in the sense of `IsSuffixTree`. For every list $w$ over
$\mathrm{Option}\,\alpha$ and every natural number $i$, the pair $(w, i)$ is an entry of $t$ if and
only if looking up $w$ in `suffixTree s`, the suffix tree of $s$ built by insertion, returns $i$. -/
theorem IsSuffixTree.mem_entries_iff_lookup_suffixTree {α : Type u} [DecidableEq α]
    [LT (Option α)] {s : List α} {t : RadixTrie (Option α) ℕ} (h : IsSuffixTree (terminated s) t)
    (w : List (Option α)) (i : ℕ) : (w, i) ∈ t.entries ↔ (suffixTree s).lookup w = some i := by
  rw [h.mem_entries, terminated_length, Nat.lt_succ_iff]
  exact ⟨fun ⟨hi, hw⟩ => hw ▸ lookup_suffix hi, eq_drop_of_lookup_suffixTree⟩

end SuffixTree

end Cslib.Algorithms.Lean
