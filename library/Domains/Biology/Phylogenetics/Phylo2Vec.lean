/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.Phylo2VecDefs
public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finset.Prod
public import Mathlib.Logic.Relation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Phylo2Vec coordinates for rooted binary tree topologies

For `n ≥ 2`, `phylo2Vec_bijection` proves that labelled insertions give a bijection between
bounded integer vectors and rooted binary topologies on `n` leaves with unordered children.
It counts all topologies and those obtained using only pendant edges. It also identifies
single-coordinate changes with `RegraftLike` moves and proves that the resulting graph
is connected with degree `(n - 1) * (n - 2)`.
-/

@[expose] public section

namespace WantedExt.Biology.Phylo2VecWanted

open MathlibExt.Biology.Phylogenetics.TreeCount
open scoped Nat

/-- Phylo2Vec vectors on `n` leaves: integer vectors $v : \mathrm{Fin}(n - 1) \to \mathbb{Z}$ with
$0 \le v(k) \le 2k$ for every `k`. Coordinate `k` is the source's coordinate $j = k + 1$, whose
range is $\{0, \dots, 2(j - 1)\}$. -/
def IntegerVectors (n : ℕ) : Type :=
  {v : Fin (n - 1) → ℤ // ∀ k, 0 ≤ v k ∧ v k ≤ 2 * (k.val : ℤ)}

/-- Vectors whose attachments are all pendant edges. -/
def BirthVectors (n : ℕ) : Type :=
  {v : IntegerVectors n // ∀ k, v.val k ≤ (k.val : ℤ)}

/-- Attach the original leaf cluster to each leaf before cherry pruning. -/
def tagLeaves : PlaneTree ℕ → PlaneTree (ℕ × Multiset ℕ)
  | .leaf i => .leaf (i, {i})
  | .node l r => .node (tagLeaves l) (tagLeaves r)

/-- Collapse the selected cherry to its lower label, retaining its original cluster. -/
def collapseCherry (i : ℕ) : PlaneTree (ℕ × Multiset ℕ) → PlaneTree (ℕ × Multiset ℕ)
  | .leaf a => .leaf a
  | .node (.leaf a) (.leaf b) =>
      if max a.1 b.1 = i then .leaf (min a.1 b.1, a.2 + b.2)
      else .node (.leaf a) (.leaf b)
  | .node l r => .node (collapseCherry i l) (collapseCherry i r)

/-- Original clusters in highest-cherry pruning order; `m - 2` rounds exclude the root. -/
def pruningClusters : ℕ → PlaneTree (ℕ × Multiset ℕ) → List (Multiset ℕ)
  | 0, _ => []
  | k + 1, t =>
      match highestCherry t with
      | none => []
      | some c => c.2 :: pruningClusters k (collapseCherry c.1 t)

/-- The edge with descendant cluster `C` has Phylo2Vec label `a` in an `m`-leaf tree.
Pendant labels are `0,…,m-1`, the root edge has label `2(m-1)`, and internal labels
`m,…,2m-3` follow highest-cherry pruning with original clusters retained. -/
def EdgeLabel (m : ℕ) (t : PlaneTree ℕ) (a : ℕ) (C : Multiset ℕ) : Prop :=
  (a < m ∧ C = {a}) ∨
    (a = 2 * (m - 1) ∧ C = t.leaves) ∨
    ∃ k : ℕ, k < m - 2 ∧ a = m + k ∧
      (pruningClusters (m - 2) (tagLeaves t))[k]? = some C

/-- Subdivide the edge above cluster `C` and attach leaf `i`, including above the root. -/
def graft (i : ℕ) (C : Multiset ℕ) (t : PlaneTree ℕ) : PlaneTree ℕ :=
  if t.leaves = C then .node t (.leaf i)
  else match t with
    | .leaf a => .leaf a
    | .node l r => .node (graft i C l) (graft i C r)

/-- The cherry on `0,1`, followed by the vector's prescribed labelled insertions. -/
inductive InsertionHistory (n : ℕ) (v : IntegerVectors n) : ℕ → PlaneTree ℕ → Prop
  | start : InsertionHistory n v 2 (.node (.leaf 0) (.leaf 1))
  | step (k : Fin (n - 1)) (t : PlaneTree ℕ) (C : Multiset ℕ)
      (hk : 2 ≤ k.val + 1)
      (ht : InsertionHistory n v (k.val + 1) t)
      (he : EdgeLabel (k.val + 1) t (v.val k).toNat C) :
      InsertionHistory n v (k.val + 2) (graft (k.val + 1) C t)

/-- A vector represents this unordered topology by the specified insertion history. -/
def Encodes (n : ℕ) (v : IntegerVectors n)
    (T : RootedBinaryTree (Finset.range n)) : Prop :=
  ∃ t : PlaneTree.On (Finset.range n),
    InsertionHistory n v n t.val ∧ (Quotient.mk _ t : RootedBinaryTree (Finset.range n)) = T

/-- Birth histories attach each new leaf to a pendant edge of an earlier leaf. -/
inductive BirthHistory : ℕ → PlaneTree ℕ → Prop
  | start : BirthHistory 2 (.node (.leaf 0) (.leaf 1))
  | step (j i : ℕ) (t : PlaneTree ℕ) (hj : 2 ≤ j) (hi : i < j)
      (ht : BirthHistory j t) : BirthHistory (j + 1) (graft j {i} t)

/-- For `n` leaves, the topologies on leaves $0, \dots, n-1$ that have a birth history: starting
from the cherry on $0, 1$, each new leaf `j` is attached to the pendant edge of an earlier leaf
$i < j$. -/
def BirthTree (n : ℕ) (T : RootedBinaryTree (Finset.range n)) : Prop :=
  ∃ t : PlaneTree.On (Finset.range n),
    BirthHistory n t.val ∧ (Quotient.mk _ t : RootedBinaryTree (Finset.range n)) = T

/-- Exactly one coordinate is changed to a different admissible value. -/
def OneEntry (n : ℕ) (v w : IntegerVectors n) : Prop :=
  ∃ k, v.val k ≠ w.val k ∧ ∀ l, l ≠ k → v.val l = w.val l

/-- Replay the same subsequent edge labels on two trees after one different attachment. -/
inductive Replay : ℕ → PlaneTree ℕ → PlaneTree ℕ →
    ℕ → PlaneTree ℕ → PlaneTree ℕ → Prop
  | start (j : ℕ) (s t : PlaneTree ℕ) : Replay j s t j s t
  | step (j k a : ℕ) (s t u v : PlaneTree ℕ) (C D : Multiset ℕ)
      (hj : 2 ≤ k) (ha : a ≤ 2 * (k - 1)) (h : Replay j s t k u v)
      (hu : EdgeLabel k u a C) (hv : EdgeLabel k v a D) :
      Replay j s t (k + 1) (graft k C u) (graft k D v)

/-- Reattach one inserted leaf to a different edge of a common prefix tree, then replay
the same later labels. This is the insertion-based meaning of "SPR-like" used here. -/
def RegraftLike (n : ℕ) (T U : RootedBinaryTree (Finset.range n)) : Prop :=
  ∃ j : ℕ, 2 ≤ j ∧ j < n ∧
    ∃ p : PlaneTree.On (Finset.range j), ∃ a b : ℕ, ∃ C D : Multiset ℕ,
      a ≠ b ∧ a ≤ 2 * (j - 1) ∧ b ≤ 2 * (j - 1) ∧
      EdgeLabel j p.val a C ∧ EdgeLabel j p.val b D ∧
      ∃ s t : PlaneTree.On (Finset.range n),
        Replay (j + 1) (graft j C p.val) (graft j D p.val) n s.val t.val ∧
        (Quotient.mk _ s : RootedBinaryTree (Finset.range n)) = T ∧
        (Quotient.mk _ t : RootedBinaryTree (Finset.range n)) = U

section

open PlaneTree

-- During pruning, keys are the surviving leaf labels. Weights record the original leaves
-- below a vertex so that an internal edge keeps its cluster when its descendants collapse.
private abbrev Tag := ℕ × Multiset ℕ
private abbrev Tagged := PlaneTree Tag
private abbrev Tree := PlaneTree ℕ
private abbrev Same := Relation.EqvGen (@PlaneTree.Swap ℕ)

private def keys (t : Tagged) := t.leaves.map Prod.fst

private def weight : Tagged → Multiset ℕ
  | .leaf x => x.2
  | .node l r => weight l + weight r

private def Internal (C : Multiset ℕ) : Tagged → Prop
  | .leaf _ => False
  | .node l r => C = weight l + weight r ∨ Internal C l ∨ Internal C r

private lemma keys_node (l r : Tagged) :
    keys (node l r) = keys l + keys r := by simp [keys, leaves]

private lemma keys_pos (t : Tagged) : 0 < (keys t).card := by
  simpa [keys, Nat.pos_iff_ne_zero] using t.leaves_ne_zero

private lemma tag_info (t : Tree) : keys (tagLeaves t) = t.leaves ∧
    weight (tagLeaves t) = t.leaves := by
  induction t with
  | leaf => simp [keys, tagLeaves, leaves, weight]
  | node l r il ir => simp [tagLeaves, keys_node, weight, il, ir, leaves]

private def Deep (l r : Tagged) := ¬ ∃ a b, l = leaf a ∧ r = leaf b

private lemma deep_eq {l r : Tagged} (h : Deep l r) (i : ℕ) :
    cherries (node l r) = cherries l ++ cherries r ∧
    collapseCherry i (node l r) = node (collapseCherry i l) (collapseCherry i r) := by
  cases l <;> cases r <;> first | exact ⟨rfl, rfl⟩ | simp [Deep] at h

private lemma cherry_key {c : Tag} {t : Tagged} (hc : c ∈ cherries t) :
    c.1 ∈ keys t := by
  induction t with
  | leaf => simp [cherries] at hc
  | node l r il ir =>
    by_cases h : Deep l r
    · rw [(deep_eq h 0).1, List.mem_append] at hc
      rw [keys_node, Multiset.mem_add]
      exact hc.imp il ir
    obtain ⟨a, b, rfl, rfl⟩ := not_not.mp h
    simp only [cherries, List.mem_singleton] at hc
    subst c
    simp [keys, leaves, max_def]
    omega

private lemma collapse_out (i : ℕ) (t : Tagged) (h : i ∉ keys t) :
    collapseCherry i t = t := by
  induction t with
  | leaf => rfl
  | node l r il ir =>
    by_cases d : Deep l r
    · rw [keys_node, Multiset.mem_add, not_or] at h
      rw [(deep_eq d i).2, il h.1, ir h.2]
    obtain ⟨a, b, rfl, rfl⟩ := not_not.mp d
    rw [collapseCherry, ite_eq_right]
    rintro rfl
    exact h (cherry_key (c := (max a.1 b.1, a.2 + b.2)) (by simp [cherries]))

-- A round removes one key. Every other internal cluster survives with its weight.
private lemma collapse_info {t : Tagged} {c : Tag} (hd : (keys t).Nodup)
    (hc : c ∈ cherries t) :
    let u := collapseCherry c.1 t
    keys t = keys u + {c.1} ∧ weight t = weight u ∧
    (∀ C, Internal C t → C ≠ c.2 → Internal C u) ∧
    ∀ d ∈ cherries t, d.1 = c.1 → d = c := by
  induction t with
  | leaf => simp [cherries] at hc
  | node l r il ir =>
    by_cases h : Deep l r
    · rw [keys_node, Multiset.nodup_add] at hd
      obtain ⟨hl, hr, ds⟩ := hd
      obtain ⟨eq, ec⟩ := deep_eq h c.1
      rw [eq, List.mem_append] at hc
      dsimp only
      rw [ec, eq, keys_node, keys_node, weight, weight]
      rcases hc with hc | hc
      · have hn := Multiset.disjoint_left.mp ds (cherry_key hc)
        obtain ⟨hk, hw, hi, hu⟩ := il hl hc
        rw [collapse_out _ _ hn, ← hw]
        refine ⟨by rw [hk, add_right_comm], rfl, ?_, ?_⟩
        · simp only [Internal, ← hw]
          exact fun C hC ne => hC.imp_right fun q => q.imp_left fun z => hi C z ne
        · intro d hd he
          rcases List.mem_append.mp hd with hd | hd
          · exact hu d hd he
          · exact (hn (he ▸ cherry_key hd)).elim
      · have hn := Multiset.disjoint_left.mp ds.symm (cherry_key hc)
        obtain ⟨hk, hw, hi, hu⟩ := ir hr hc
        rw [collapse_out _ _ hn, ← hw]
        refine ⟨by rw [hk, add_assoc], rfl, ?_, ?_⟩
        · simp only [Internal, ← hw]
          exact fun C hC ne => hC.imp_right fun q => q.imp_right fun z => hi C z ne
        · intro d hd he
          rcases List.mem_append.mp hd with hd | hd
          · exact (hn (he ▸ cherry_key hd)).elim
          · exact hu d hd he
    obtain ⟨a, b, rfl, rfl⟩ := not_not.mp h
    simp only [cherries, List.mem_singleton] at hc
    subst c
    have e : ({a.1} : Multiset ℕ) + {b.1} = {min a.1 b.1} + {max a.1 b.1} := by
      rcases le_total a.1 b.1 with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h, add_comm]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [collapseCherry, keys, leaves] using e
    · simp [collapseCherry, weight]
    · simp [Internal, weight]
    · simp [cherries]

private def chooseHigher (best : Option Tag) (c : Tag) :=
  match best with
  | none => some c
  | some b => some (if b.1 < c.1 then c else b)

private lemma best_tail (L : List Tag) (a : Tag) :
    ∃ c ∈ a :: L, L.foldl chooseHigher (some a) = some c ∧
      ∀ b ∈ a :: L, b.1 ≤ c.1 := by
  induction L generalizing a with
  | nil => exact ⟨a, by simp, rfl, by simp⟩
  | cons x xs ih =>
    let y := if a.1 < x.1 then x else a
    obtain ⟨c, hc, e, h⟩ := ih y
    have hy := h y List.mem_cons_self
    have ha : a.1 ≤ y.1 ∧ x.1 ≤ y.1 ∧ (y = x ∨ y = a) := by
      unfold y
      split <;> simp <;> omega
    refine ⟨c, ?_, e, ?_⟩
    · rcases List.mem_cons.mp hc with rfl | hc
      · simp only [List.mem_cons]
        exact ha.2.2.elim (fun h => .inr (.inl h)) Or.inl
      · simp [hc]
    · intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | rfl | hb
      · exact ha.1.trans hy
      · exact ha.2.1.trans hy
      · exact h b (List.mem_cons_of_mem _ hb)

private lemma best_spec (t : Tagged) :
    (cherries t = [] ∧ highestCherry t = none) ∨
    ∃ c ∈ cherries t, highestCherry t = some c ∧ ∀ b ∈ cherries t, b.1 ≤ c.1 := by
  change (_ ∧ List.foldl chooseHigher none (cherries t) = none) ∨
    ∃ c ∈ cherries t, List.foldl chooseHigher none (cherries t) = some c ∧ _
  cases cherries t with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons x xs => exact .inr (best_tail xs x)

private lemma no_cherries {t : Tagged} (h : cherries t = []) :
    (keys t).card = 1 := by
  induction t with
  | leaf => simp [keys, leaves]
  | node l r il ir =>
    by_cases d : Deep l r
    · rw [(deep_eq d 0).1, List.append_eq_nil_iff] at h
      have hl := il h.1
      have hr := ir h.2
      have small (u : Tagged) (hu : (keys u).card = 1) : ∃ a, u = leaf a := by
        cases u with
        | leaf a => exact ⟨a, rfl⟩
        | node a b =>
          rw [keys_node, Multiset.card_add] at hu
          have := keys_pos a
          have := keys_pos b
          omega
      obtain ⟨a, ha⟩ := small l hl
      obtain ⟨b, hb⟩ := small r hr
      exact (d ⟨a, b, ha, hb⟩).elim
    obtain ⟨a, b, rfl, rfl⟩ := not_not.mp d
    simp [cherries] at h

private lemma internal_size {C : Multiset ℕ} {t : Tagged} (h : Internal C t) :
    2 ≤ (keys t).card ∧ (C ≠ weight t → 3 ≤ (keys t).card) := by
  induction t with
  | leaf => contradiction
  | node l r il ir =>
    rw [keys_node, Multiset.card_add]
    have := keys_pos l
    have := keys_pos r
    refine ⟨by omega, fun ne => ?_⟩
    rw [Internal] at h
    rcases h with e | hl | hr
    · exact (ne e).elim
    · have := (il hl).1
      omega
    · have := (ir hr).1
      omega

-- A proper internal cluster must be selected before only two keys remain.
private lemma covered {C : Multiset ℕ} {t : Tagged} (k : ℕ) (hd : (keys t).Nodup)
    (hs : (keys t).card ≤ k + 2) (h : Internal C t) (ne : C ≠ weight t) :
    ∃ i < k, (pruningClusters k t)[i]? = some C := by
  induction k generalizing t with
  | zero => have := (internal_size h).2 ne; omega
  | succ k ih =>
    rcases best_spec t with ⟨e, _⟩ | ⟨c, hc, e, _⟩
    · have := no_cherries e
      have := (internal_size h).1
      omega
    rw [pruningClusters, e]
    by_cases eq : C = c.2
    · exact ⟨0, Nat.zero_lt_succ _, by simp [eq]⟩
    obtain ⟨hk, hw, hi, _⟩ := collapse_info hd hc
    rw [hk, Multiset.nodup_add] at hd
    rw [hk, Multiset.card_add, Multiset.card_singleton] at hs
    obtain ⟨i, hi, he⟩ := ih hd.1 (by omega) (hi C h eq) (hw ▸ ne)
    exact ⟨i + 1, by omega, he⟩

-- A swap preserves the available cherries. After a collapse the swap either survives
-- or disappears because its two children have merged.
private lemma swap_round {s t : Tagged} (h : Swap s t) (i : ℕ) :
    (∀ c, c ∈ cherries s ↔ c ∈ cherries t) ∧
    (collapseCherry i s = collapseCherry i t ∨ Swap (collapseCherry i s) (collapseCherry i t)) := by
  induction h with
  | root l r =>
    by_cases d : Deep l r
    · have d' : Deep r l := fun ⟨a, b, ha, hb⟩ => d ⟨b, a, hb, ha⟩
      rw [(deep_eq d i).1, (deep_eq d' i).1, (deep_eq d i).2, (deep_eq d' i).2]
      exact ⟨by simp [or_comm], .inr (.root _ _)⟩
    obtain ⟨a, b, rfl, rfl⟩ := not_not.mp d
    constructor
    · simp [cherries, max_comm, add_comm]
    · simp only [collapseCherry, max_comm b.1 a.1, min_comm b.1 a.1, add_comm b.2 a.2]
      split
      · exact .inl rfl
      · exact .inr (.root _ _)
  | @left l l' r h ih =>
    have d : Deep l r := by cases h <;> simp [Deep]
    have d' : Deep l' r := by cases h <;> simp [Deep]
    rw [(deep_eq d i).1, (deep_eq d' i).1, (deep_eq d i).2, (deep_eq d' i).2]
    refine ⟨by simp only [List.mem_append, ih.1, implies_true], ?_⟩
    exact ih.2.imp (fun e => by rw [e]) (.left _)
  | @right l r r' h ih =>
    have d : Deep l r := by cases h <;> simp [Deep]
    have d' : Deep l r' := by cases h <;> simp [Deep]
    rw [(deep_eq d i).1, (deep_eq d' i).1, (deep_eq d i).2, (deep_eq d' i).2]
    refine ⟨by simp only [List.mem_append, ih.1, implies_true], ?_⟩
    exact ih.2.imp (fun e => by rw [e]) (.right _)

private lemma swap_order {s t : Tagged} (h : Swap s t) (hd : (keys s).Nodup) (k : ℕ) :
    pruningClusters k s = pruningClusters k t := by
  induction k generalizing s t with
  | zero => rfl
  | succ k ih =>
    have hm := (swap_round h 0).1
    rw [pruningClusters, pruningClusters]
    rcases best_spec s with ⟨es, hs⟩ | ⟨a, ha, hs, ma⟩ <;>
      rcases best_spec t with ⟨et, ht⟩ | ⟨b, hb, ht, mb⟩
    · rw [hs, ht]
    · have := (hm b).mpr hb
      simp [es] at this
    · have := (hm a).mp ha
      simp [et] at this
    have hb' := (hm b).mpr hb
    obtain ⟨hk, _, _, hu⟩ := collapse_info hd ha
    have he := hu b hb' (le_antisymm (ma b hb') (mb a ((hm a).mp ha)))
    subst b
    rw [hs, ht]
    dsimp only
    rw [hk, Multiset.nodup_add] at hd
    rcases (swap_round h a.1).2 with e | e
    · rw [e]
    · rw [ih e hd.1]

private lemma tag_swap {s t : Tree} (h : Swap s t) : Swap (tagLeaves s) (tagLeaves t) := by
  induction h with
  | root => exact .root _ _
  | left _ _ ih => exact .left _ ih
  | right _ _ ih => exact .right _ ih

private lemma graft_swap {s t : Tree} (h : Swap s t) (i : ℕ) (C : Multiset ℕ) :
    Swap (graft i C s) (graft i C t) := by
  induction h with
  | root l r =>
    unfold graft
    rw [← swap_leaves (Swap.root l r)]
    split
    · exact .left _ (.root _ _)
    · exact .root _ _
  | @left l l' r h ih =>
    unfold graft
    rw [← swap_leaves (Swap.left r h)]
    split
    · exact .left _ (.left _ h)
    · exact .left _ ih
  | @right l r r' h ih =>
    unfold graft
    rw [← swap_leaves (Swap.right l h)]
    split
    · exact .left _ (.right _ h)
    · exact .right _ ih

private lemma same_info {s t : Tree} (h : Same s t) :
    s.leaves = t.leaves ∧ (∀ i C, Same (graft i C s) (graft i C t)) ∧
    (s.leaves.Nodup → ∀ k, pruningClusters k (tagLeaves s) = pruningClusters k (tagLeaves t)) := by
  induction h with
  | rel s t h =>
    exact ⟨swap_leaves h, fun i C => .rel _ _ (graft_swap h i C),
      fun hd => swap_order (tag_swap h) (by rwa [(tag_info s).1])⟩
  | refl => exact ⟨rfl, fun _ _ => .refl _, fun _ _ => rfl⟩
  | symm s t _ ih =>
    exact ⟨ih.1.symm, fun i C => .symm _ _ (ih.2.1 i C),
      fun hd k => (ih.2.2 (ih.1.symm ▸ hd) k).symm⟩
  | trans s t u _ _ ih jh =>
    exact ⟨ih.1.trans jh.1, fun i C => .trans _ _ _ (ih.2.1 i C) (jh.2.1 i C),
      fun hd k => (ih.2.2 hd k).trans (jh.2.2 (ih.1 ▸ hd) k)⟩

private lemma edge_same {s t : Tree} {m a : ℕ} {C : Multiset ℕ} (h : Same s t)
    (hd : s.leaves.Nodup) : EdgeLabel m s a C ↔ EdgeLabel m t a C := by
  obtain ⟨e, _, p⟩ := same_info h
  unfold EdgeLabel
  rw [e, p hd]

private lemma edge_unique {m a : ℕ} {t : Tree} {C D : Multiset ℕ}
    (hm : 2 ≤ m) (h : EdgeLabel m t a C) (g : EdgeLabel m t a D) : C = D := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨k, h1, h2, hk⟩ <;>
    rcases g with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨l, h3, h4, hl⟩ <;> try first | rfl | omega
  have : k = l := by omega
  subst l
  exact Option.some.inj (hk.symm.trans hl)

-- Peel the newest leaf, remembering a witness leaf in the exposed cluster.
private def Site (p : Tree) (C : Multiset ℕ) : Prop :=
  (∃ x ∈ p.leaves, C = {x}) ∨ Internal C (tagLeaves p)

private def Peeled (i : ℕ) (t : Tree) : Prop :=
  ∃ p C, p.leaves + {i} = t.leaves ∧ Same (graft i C p) t ∧ Site p C ∧
    C.card ≤ p.leaves.card ∧ ∃ x ∈ C, x ∈ p.leaves

private lemma whole (p : Tree) : Site p p.leaves := by
  cases p with
  | leaf x => exact .inl ⟨x, by simp [leaves], rfl⟩
  | node l r =>
    right
    rw [tagLeaves, Internal, (tag_info l).2, (tag_info r).2]
    exact .inl rfl

private lemma untouched (i : ℕ) {x : ℕ} {C : Multiset ℕ} (hx : x ∈ C) (t : Tree)
    (hn : x ∉ t.leaves) : graft i C t = t := by
  induction t with
  | leaf a =>
    rw [graft, ite_eq_right]
    intro e
    exact (hn (e.symm ▸ hx)).elim
  | node l r il ir =>
    have ne : (node l r).leaves ≠ C := fun e => hn (e.symm ▸ hx)
    rw [leaves, Multiset.mem_add, not_or] at hn
    rw [graft, ite_eq_right ne]
    exact congrArg₂ node (il hn.1) (ir hn.2)

private lemma extend_peel {i : ℕ} {l r : Tree} (hd : Disjoint l.leaves r.leaves)
    (h : l = leaf i ∨ Peeled i l) : Peeled i (node l r) := by
  rcases h with rfl | ⟨p, C, hp, he, hs, hc, x, hx, hx'⟩
  · obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero r.leaves_ne_zero
    refine ⟨r, r.leaves, add_comm _ _, ?_, whole r, le_rfl, x, hx, hx⟩
    rw [graft.eq_def, ite_eq_left rfl]
    exact .rel _ _ (.root _ _)
  have hn : x ∉ r.leaves := Multiset.disjoint_left.mp hd (by
    rw [← hp, Multiset.mem_add]
    exact .inl hx')
  have nc : (node p r).leaves ≠ C := by
    intro e
    have := congrArg Multiset.card e
    rw [leaves, Multiset.card_add] at this
    have hr := Multiset.card_pos.mpr r.leaves_ne_zero
    omega
  refine ⟨node p r, C, ?_, ?_, ?_, ?_, x, hx, ?_⟩
  · rw [leaves, leaves, add_right_comm, hp]
  · rw [graft, ite_eq_right nc]
    exact eqvGen_swap_node he (by rw [untouched i hx r hn]; exact .refl _)
  · rcases hs with ⟨a, ha, e⟩ | hi
    · exact .inl ⟨a, Multiset.mem_add.mpr (.inl ha), e⟩
    · right
      rw [tagLeaves, Internal]
      exact .inr (.inl hi)
  · rw [leaves, Multiset.card_add]
    omega
  · exact Multiset.mem_add.mpr (.inl hx')

private lemma peel {i : ℕ} {t : Tree} (hd : t.leaves.Nodup) (hi : i ∈ t.leaves) :
    t = leaf i ∨ Peeled i t := by
  induction t with
  | leaf a =>
    rw [leaves, Multiset.mem_singleton] at hi
    exact .inl (by rw [hi])
  | node l r il ir =>
    obtain ⟨hl, hr, ds⟩ := Multiset.nodup_add.mp hd
    right
    rcases Multiset.mem_add.mp hi with hi | hi
    · exact extend_peel ds (il hl hi)
    obtain ⟨p, C, hp, he, hs⟩ := extend_peel ds.symm (ir hr hi)
    exact ⟨p, C, hp.trans (add_comm _ _), .trans _ _ _ he (.rel _ _ (.root _ _)), hs⟩

private abbrev Valid (m : ℕ) (t : Tree) := t.leaves = (Finset.range m).val

private lemma valid_nd {m : ℕ} {t : Tree} (h : Valid m t) : t.leaves.Nodup := by
  rw [h]
  exact Finset.nodup _

private lemma edge_of_site {m : ℕ} {p : Tree} {C : Multiset ℕ} (hm : 2 ≤ m)
    (hp : Valid m p) (hs : Site p C) : ∃ a ≤ 2 * (m - 1), EdgeLabel m p a C := by
  rcases hs with ⟨x, hx, rfl⟩ | hi
  · rw [hp, Finset.mem_val, Finset.mem_range] at hx
    exact ⟨x, by omega, .inl ⟨hx, rfl⟩⟩
  by_cases h : C = p.leaves
  · exact ⟨_, le_rfl, .inr (.inl ⟨rfl, h⟩)⟩
  obtain ⟨hk, hw⟩ := tag_info p
  obtain ⟨k, hlt, e⟩ := covered (m - 2) (by rw [hk]; exact valid_nd hp)
    (by rw [hk, hp, ← Finset.card_def, Finset.card_range]; omega) hi (by rwa [hw])
  exact ⟨m + k, by omega, .inr (.inr ⟨k, hlt, rfl, e⟩)⟩

private lemma last_edge {m : ℕ} {t : Tree} (hm : 2 ≤ m) (ht : Valid (m + 1) t) :
    ∃ p a C, Valid m p ∧ a ≤ 2 * (m - 1) ∧ EdgeLabel m p a C ∧ Same (graft m C p) t := by
  have hi : m ∈ t.leaves := by simp [ht]
  rcases peel (valid_nd ht) hi with rfl | ⟨p, C, hp, he, hs, _⟩
  · have := congrArg Multiset.card ht
    simp [leaves] at this
    omega
  have hv : Valid m p := by
    apply add_right_cancel (b := ({m} : Multiset ℕ))
    rw [hp, ht, Finset.range_add_one, Finset.insert_val_of_notMem (by simp)]
    rw [add_comm, Multiset.singleton_add]
  obtain ⟨a, ha, h⟩ := edge_of_site hm hv hs
  exact ⟨p, a, C, hv, ha, h, he⟩

private abbrev Topology (n : ℕ) := RootedBinaryTree (Finset.range n)
private abbrev Index (n : ℕ) := Fin (n - 1)

private lemma count_top (n : ℕ) (hn : 2 ≤ n) : Nat.card (Topology n) = (2 * n - 3)‼ := by
  simpa using nat_card_rootedBinaryTree (Finset.range n) ⟨0, Finset.mem_range.mpr (by omega)⟩

private def digits (n : ℕ) : IntegerVectors n ≃ ((k : Index n) → Fin (2 * k.val + 1)) where
  toFun v k := ⟨(v.val k).toNat, by have := v.property k; omega⟩
  invFun u := ⟨fun k => (u k).val, fun k => by have := (u k).isLt; dsimp; omega⟩
  left_inv v := Subtype.ext (funext fun k => Int.toNat_of_nonneg (v.property k).1)
  right_inv u := funext fun k => Fin.ext (Int.toNat_natCast _)

private def birthDigits (n : ℕ) : BirthVectors n ≃ ((k : Index n) → Fin (k.val + 1)) where
  toFun v k := ⟨(v.val.val k).toNat, by have := v.property k; omega⟩
  invFun u :=
    ⟨⟨fun k => (u k).val, fun k => by have := (u k).isLt; dsimp; omega⟩,
      fun k => by have := (u k).isLt; dsimp; omega⟩
  left_inv v := Subtype.ext (Subtype.ext (funext fun k =>
    Int.toNat_of_nonneg (v.val.property k).1))
  right_inv u := funext fun k => Fin.ext (Int.toNat_natCast _)

private lemma count_vec (n : ℕ) :
    Nat.card (IntegerVectors n) = ∏ k ∈ Finset.range (n - 1), (2 * k + 1) := by
  rw [Nat.card_congr (digits n), Nat.card_eq_fintype_card, Fintype.card_pi]
  simp only [Fintype.card_fin]
  exact Fin.prod_univ_eq_prod_range (fun k => 2 * k + 1) _

private lemma count_birth (n : ℕ) : Nat.card (BirthVectors n) = (n - 1).factorial := by
  rw [Nat.card_congr (birthDigits n), Nat.card_eq_fintype_card, Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Fin.prod_univ_eq_prod_range (fun k => k + 1), Finset.prod_range_add_one_eq_factorial]

private lemma odd_prod (n : ℕ) (hn : 2 ≤ n) :
    (∏ k ∈ Finset.range (n - 1), (2 * k + 1)) = (2 * n - 3)‼ := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [show m + 1 - 1 = m - 1 + 1 by omega, Finset.prod_range_succ, ih,
      show 2 * (m + 1) - 3 = 2 * m - 3 + 2 by omega, Nat.doubleFactorial_add_two,
      show 2 * (m - 1) + 1 = 2 * m - 3 + 2 by omega, mul_comm]

variable {n m j : ℕ} {v w : IntegerVectors n} {s t : PlaneTree ℕ}

private def put (v : IntegerVectors n) (k : Index n) (x : ℤ)
    (hx : 0 ≤ x ∧ x ≤ 2 * (k.val : ℤ)) : IntegerVectors n :=
  ⟨fun l => if l = k then x else v.val l, fun l => by
    dsimp only
    split
    · subst l
      exact hx
    · exact v.property l⟩

private lemma transfer {n' : ℕ} {w' : IntegerVectors n'} (h : InsertionHistory n v m t)
    (le : m ≤ n') (e : ∀ k : Index n, ∀ l : Index n', k.val + 1 < m →
      l.val = k.val → v.val k = w'.val l) : InsertionHistory n' w' m t := by
  induction h with
  | start => exact .start
  | step k p C hk _ he ih =>
    let l : Index n' := ⟨k.val, by omega⟩
    rw [e k l (by omega) rfl] at he
    exact .step l p C hk (ih (by omega) (fun a b ha => e a b (by omega))) he

private lemma invert_step (h : InsertionHistory n v m t) (hj : 2 ≤ j) (hm : m = j + 1) :
    ∃ k : Index n, ∃ p C, k.val + 1 = j ∧ InsertionHistory n v j p ∧
      EdgeLabel j p (v.val k).toNat C ∧ t = graft j C p := by
  cases h with
  | start => omega
  | step k p C hk hp he =>
    have e : j = k.val + 1 := by omega
    subst j
    exact ⟨k, p, C, rfl, hp, he, rfl⟩

private lemma at_two (h : InsertionHistory n v m t) (hm : m = 2) :
    t = node (leaf 0) (leaf 1) := by
  cases h with
  | start => rfl
  | step => omega

private lemma deterministic (h : InsertionHistory n v m s) (g : InsertionHistory n v m t) :
    s = t := by
  induction h generalizing t with
  | start => exact (at_two g rfl).symm
  | step k p C hk _ he ih =>
    obtain ⟨l, q, D, el, hq, hd, rfl⟩ := invert_step g hk rfl
    have e : l = k := Fin.ext (by omega)
    subst l
    obtain rfl := ih hq
    rw [edge_unique hk he hd]

-- An initial segment of a code can represent any drawing of the same topology.
private def Follows (v : IntegerVectors n) (m : ℕ) (t : Tree) :=
  ∃ s, InsertionHistory n v m s ∧ Same s t

private def slot (m n : ℕ) (hm : 2 ≤ m) (hn : m < n) : Index n :=
  ⟨m - 1, by omega⟩

private lemma advance {a : ℕ} {C : Multiset ℕ} (hm : 2 ≤ m) (hn : m < n)
    (h : Follows v m t) (hd : t.leaves.Nodup) (ha : a ≤ 2 * (m - 1))
    (he : EdgeLabel m t a C) :
    ∃ w : IntegerVectors n, Follows w (m + 1) (graft m C t) ∧
      w.val (slot m n hm hn) = a ∧ ∀ l : Index n, l.val ≠ m - 1 → w.val l = v.val l := by
  let k := slot m n hm hn
  have ek : k.val = m - 1 := rfl
  have em : k.val + 1 = m := by omega
  let w := put v k a (by omega)
  have ew : w.val k = a := by simp [w, put]
  have el (l : Index n) (ne : l.val ≠ m - 1) : w.val l = v.val l := by
    have : l ≠ k := fun e => ne (e ▸ ek)
    simp [w, put, this]
  refine ⟨w, ?_, ew, el⟩
  obtain ⟨s, hs, e⟩ := h
  have hs' : InsertionHistory n w m s := by
    apply transfer hs hn.le
    intro i l hi eq
    obtain rfl : l = i := Fin.ext eq
    exact (el l (by omega)).symm
  have hsnd : s.leaves.Nodup := by rwa [(same_info e).1]
  have he' := (edge_same e hsnd).mpr he
  refine ⟨_, ?_, (same_info e).2.1 m C⟩
  have step := InsertionHistory.step (v := w) k s C (by omega) (em.symm ▸ hs')
    (by rw [em, ew, Int.toNat_natCast]; exact he')
  simp only [em, show k.val + 2 = m + 1 by omega] at step
  exact step

private def zeroVec (n : ℕ) : IntegerVectors n :=
  ⟨fun _ => 0, fun _ => by simp⟩

private lemma start_valid : Valid 2 (node (leaf 0) (leaf 1)) := by
  unfold Valid
  decide

private lemma reachable (ht : Valid m t) (hm : 2 ≤ m) (hn : m ≤ n) :
    ∃ v : IntegerVectors n, Follows v m t := by
  induction m, hm using Nat.le_induction generalizing t with
  | base =>
    have hsub : Subsingleton (Topology 2) :=
      (Nat.card_eq_one_iff_unique.mp (count_top 2 le_rfl)).1
    let p : On (Finset.range 2) := ⟨_, start_valid⟩
    let q : On (Finset.range 2) := ⟨t, ht⟩
    have eq : (Quotient.mk _ p : Topology 2) = Quotient.mk _ q :=
      @Subsingleton.elim (Topology 2) hsub _ _
    exact ⟨zeroVec n, _, .start, Quotient.exact eq⟩
  | succ j hj ih =>
    obtain ⟨p, a, C, hp, ha, he, eq⟩ := last_edge hj ht
    obtain ⟨u, hu⟩ := ih hp (by omega)
    obtain ⟨v, ⟨s, hs, e⟩, _⟩ := advance hj hn hu (valid_nd hp) ha he
    exact ⟨v, s, hs, .trans _ _ _ e eq⟩

private lemma encode_of_follow (ht : Valid n t) (h : Follows v n t) :
    Encodes n v (Quotient.mk _ (⟨t, ht⟩ : On (Finset.range n))) := by
  obtain ⟨s, hs, e⟩ := h
  exact ⟨⟨s, (same_info e).1.trans ht⟩, hs, Quotient.sound e⟩

private lemma encode_unique {T U : Topology n} (h : Encodes n v T) (g : Encodes n v U) :
    T = U := by
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨q, hq, rfl⟩ := g
  rw [show p = q from Subtype.ext (deterministic hp hq)]

-- Choose a code for each topology. Determinism and the equal counts make this an equivalence.
private lemma coding (n : ℕ) (hn : 2 ≤ n) :
    ∃ e : IntegerVectors n ≃ Topology n, ∀ v T, e v = T ↔ Encodes n v T := by
  have allT (T : Topology n) : ∃ v, Encodes n v T := by
    induction T using Quotient.inductionOn with
    | _ p =>
      obtain ⟨v, hv⟩ := reachable (t := p.val) p.property hn le_rfl
      exact ⟨v, encode_of_follow p.property hv⟩
  choose g hg using allT
  have instFiniteVec : Finite (IntegerVectors n) := Finite.of_injective _ (digits n).injective
  have bij : Function.Bijective g := by
    apply (Nat.bijective_iff_injective_and_card g).mpr
    refine ⟨?_, by rw [count_vec, odd_prod n hn, count_top n hn]⟩
    intro T U eq
    exact encode_unique (eq ▸ hg T : Encodes n (g U) T) (hg U)
  let e := (Equiv.ofBijective g bij).symm
  have spec (v : IntegerVectors n) : Encodes n v (e v) := by
    have h := hg (e v)
    rwa [show g (e v) = v from e.symm_apply_apply v] at h
  exact ⟨e, fun v T => ⟨fun h => h ▸ spec v, encode_unique (spec v)⟩⟩

-- Truncate the vector to m leaves. Its encoding supplies a valid drawing, and determinism
-- identifies that drawing with the one in the given history.
private lemma history_valid (h : InsertionHistory n v m t) (hm : 2 ≤ m) (hn : m ≤ n) :
    Valid m t := by
  let w : IntegerVectors m :=
    ⟨fun k => v.val ⟨k.val, by omega⟩, fun k => v.property ⟨k.val, by omega⟩⟩
  have hw : InsertionHistory m w m t := by
    apply transfer h le_rfl
    intro k l _ eq
    exact congrArg v.val (Fin.ext eq.symm)
  obtain ⟨e, he⟩ := coding m hm
  obtain ⟨p, hp, _⟩ := (he w (e w)).mp rfl
  rw [deterministic hw hp]
  exact p.property

private lemma follows_nd (h : Follows v m t) (hm : 2 ≤ m) (hn : m ≤ n) : t.leaves.Nodup := by
  obtain ⟨s, hs, e⟩ := h
  rw [← (same_info e).1]
  exact valid_nd (history_valid hs hm hn)

private lemma first_zero (v : IntegerVectors n) (k : Index n) (h : k.val = 0) :
    v.val k = 0 := by
  have := v.property k
  omega

private lemma digit_bound (v : IntegerVectors n) (k : Index n) :
    (v.val k).toNat ≤ 2 * (k.val + 1 - 1) := by
  have := v.property k
  omega

private lemma pendant_history (h : InsertionHistory n v m t)
    (hv : ∀ k, v.val k ≤ (k.val : ℤ)) : BirthHistory m t := by
  induction h with
  | start => exact .start
  | step k p C hk _ he ih =>
    have hx := hv k
    rcases he with ⟨hi, rfl⟩ | ⟨e, _⟩ | ⟨i, _, e, _⟩
    · exact .step _ _ _ hk hi ih
    · omega
    · omega

private lemma birth_code (h : BirthHistory m t) (hn : m ≤ n) :
    ∃ v : IntegerVectors n, Follows v m t ∧ ∀ k, v.val k ≤ (k.val : ℤ) := by
  induction h with
  | start => exact ⟨zeroVec n, ⟨_, .start, .refl _⟩, by simp [zeroVec]⟩
  | step j i p hj hi _ ih =>
    obtain ⟨v, hv, bv⟩ := ih (by omega)
    obtain ⟨w, hw, ew, el⟩ := advance (a := i) (C := {i}) hj hn hv
      (follows_nd hv hj (by omega)) (by omega) (.inl ⟨hi, rfl⟩)
    refine ⟨w, hw, fun k => ?_⟩
    by_cases e : k.val = j - 1
    · have eq : k = slot j n hj hn := Fin.ext e
      rw [eq, ew, slot]
      dsimp
      omega
    · rw [el k e]
      exact bv k

private lemma birth_iff (e : IntegerVectors n ≃ Topology n)
    (he : ∀ v T, e v = T ↔ Encodes n v T) (v : IntegerVectors n) :
    BirthTree n (e v) ↔ ∀ k, v.val k ≤ (k.val : ℤ) := by
  constructor
  · rintro ⟨p, hp, eq⟩
    obtain ⟨w, hw, bw⟩ := birth_code hp le_rfl
    have h := (he w _).mpr (encode_of_follow p.property hw)
    rwa [e.injective (h.trans eq)] at bw
  · intro hv
    obtain ⟨p, hp, eq⟩ := (he v _).mp rfl
    exact ⟨p, pendant_history hp hv, eq⟩

-- Compare two histories at the changed coordinate, then keep the common suffix as a replay.
private lemma paired {k : Index n} (hk : 2 ≤ k.val + 1)
    (eq : ∀ l, l ≠ k → v.val l = w.val l)
    (hs : InsertionHistory n v m s) (ht : InsertionHistory n w m t)
    (hm : k.val + 1 < m) :
    ∃ p C D, Valid (k.val + 1) p ∧ EdgeLabel (k.val + 1) p (v.val k).toNat C ∧
      EdgeLabel (k.val + 1) p (w.val k).toNat D ∧
      Replay (k.val + 2) (graft (k.val + 1) C p) (graft (k.val + 1) D p) m s t := by
  induction hs generalizing t with
  | start => omega
  | step l p C hl hp he ih =>
    obtain ⟨i, q, D, ei, hq, hd, rfl⟩ := invert_step ht hl rfl
    have e : i = l := Fin.ext (by omega)
    subst i
    by_cases h : l = k
    · subst l
      have hp' : InsertionHistory n w (k.val + 1) p := by
        apply transfer hp (by omega)
        intro a b ha eb
        have e : b = a := Fin.ext eb
        rw [e]
        exact eq a (fun h => by rw [h] at ha; omega)
      obtain rfl := deterministic hp' hq
      exact ⟨_, C, D, history_valid hp hk (by omega), he, hd, .start _ _ _⟩
    · have ne : l.val ≠ k.val := fun e => h (Fin.ext e)
      obtain ⟨u, A, B, hu, ha, hb, r⟩ := ih hq (by omega)
      rw [← eq l h] at hd
      exact ⟨u, A, B, hu, ha, hb, .step _ _ _ _ _ _ _ C D hl (digit_bound v l) r he hd⟩

private lemma move_of_entry {T U : Topology n} (hv : Encodes n v T) (hw : Encodes n w U)
    (h : OneEntry n v w) : RegraftLike n T U := by
  obtain ⟨k, ne, eq⟩ := h
  have hk : 2 ≤ k.val + 1 := by
    by_contra! h
    exact ne ((first_zero v k (by omega)).trans (first_zero w k (by omega)).symm)
  obtain ⟨s, hs, rfl⟩ := hv
  obtain ⟨t, ht, rfl⟩ := hw
  obtain ⟨p, C, D, hp, he, hd, hr⟩ := paired hk eq hs ht (by omega)
  have nx : (v.val k).toNat ≠ (w.val k).toNat := by
    have := v.property k
    have := w.property k
    omega
  exact ⟨k.val + 1, hk, by omega, ⟨p, hp⟩, _, _, C, D, nx, digit_bound v k, digit_bound w k,
    he, hd, s, t, hr, rfl, rfl⟩

private def DifferentAt (k : Index n) (m : ℕ) (s t : Tree) :=
  k.val + 1 < m ∧ ∃ v w : IntegerVectors n, Follows v m s ∧ Follows w m t ∧
    v.val k ≠ w.val k ∧ ∀ l, l ≠ k → v.val l = w.val l

private lemma replay_codes {k : Index n} {u z : Tree} (r : Replay j s t m u z)
    (h : DifferentAt k j s t) (hm : m ≤ n) : DifferentAt k m u z := by
  induction r with
  | start => exact h
  | step m a s t u z C D hj ha _ hu hz ih =>
    obtain ⟨hk, v, w, hv, hw, ne, e⟩ := ih h (by omega)
    obtain ⟨x, hx, ex, fx⟩ := advance hj hm hv (follows_nd hv hj (by omega)) ha hu
    obtain ⟨y, hy, ey, fy⟩ := advance hj hm hw (follows_nd hw hj (by omega)) ha hz
    refine ⟨by omega, x, y, hx, hy, ?_, ?_⟩
    · rwa [fx k (by omega), fy k (by omega)]
    · intro l hl
      by_cases el : l.val = m - 1
      · rw [show l = slot m n hj hm from Fin.ext el, ex, ey]
      · rw [fx l el, fy l el, e l hl]

private lemma entry_of_move (e : IntegerVectors n ≃ Topology n)
    (he : ∀ v T, e v = T ↔ Encodes n v T)
    (h : RegraftLike n (e v) (e w)) : OneEntry n v w := by
  obtain ⟨j, hj, hn, p, a, b, C, D, ne, ha, hb, hc, hd, s, t, r, es, et⟩ := h
  obtain ⟨u, hu⟩ := reachable (t := p.val) p.property hj hn.le
  have nd := valid_nd (t := p.val) p.property
  obtain ⟨x, hx, ex, fx⟩ := advance hj hn hu nd ha hc
  obtain ⟨y, hy, ey, fy⟩ := advance hj hn hu nd hb hd
  let k := slot j n hj hn
  have ek : k.val = j - 1 := rfl
  have h0 : DifferentAt k (j + 1) (graft j C p.val) (graft j D p.val) := by
    refine ⟨by omega, x, y, hx, hy, ?_, ?_⟩
    · change x.val k = a at ex
      change y.val k = b at ey
      omega
    · intro l hl
      have el : l.val ≠ j - 1 := fun h => hl (Fin.ext h)
      rw [fx l el, fy l el]
  obtain ⟨_, f, g, hf, hg, ef, eg⟩ := replay_codes r h0 le_rfl
  have fv := e.injective (((he f _).mpr (encode_of_follow s.property hf)).trans es)
  have gw := e.injective (((he g _).mpr (encode_of_follow t.property hg)).trans et)
  rw [← fv, ← gw]
  exact ⟨k, ef, eg⟩

private lemma moves (e : IntegerVectors n ≃ Topology n)
    (he : ∀ v T, e v = T ↔ Encodes n v T) (v w : IntegerVectors n) :
    RegraftLike n (e v) (e w) ↔ OneEntry n v w :=
  ⟨entry_of_move e he, move_of_entry ((he v _).mp rfl) ((he w _).mp rfl)⟩

-- Neighbors are indexed by a position and one of the other digits at that position.
private abbrev Alternative (v : IntegerVectors n) (k : Index n) :=
  {x : Fin (2 * k.val + 1) // x ≠ digits n v k}

private def changeAt (v : IntegerVectors n) (a : Σ k, Alternative v k) :
    {w // OneEntry n v w} := by
  obtain ⟨k, x⟩ := a
  refine ⟨put v k x.val.val (by have := x.val.isLt; omega), k, ?_, ?_⟩
  · simp only [put, ite_true]
    intro h
    apply x.property
    apply Fin.ext
    change x.val.val = (v.val k).toNat
    omega
  · intro l hl
    simp [put, hl]

private lemma change_bijective (v : IntegerVectors n) : Function.Bijective (changeAt v) := by
  constructor
  · rintro ⟨k, x⟩ ⟨l, y⟩ h
    have he (i : Index n) := congrArg (fun w => w.val.val i) h
    have hk : k = l := by
      by_contra ne
      have e := he k
      simp [changeAt, put, ne] at e
      apply x.property
      apply Fin.ext
      change x.val.val = (v.val k).toNat
      omega
    subst l
    have ex : x.val.val = y.val.val := by simpa [changeAt, put] using he k
    rw [show x = y from Subtype.ext (Fin.ext ex)]
  · rintro ⟨w, k, ne, eq⟩
    have d : digits n w k ≠ digits n v k := by
      intro h
      have e := congrArg Fin.val h
      change (w.val k).toNat = (v.val k).toNat at e
      have := v.property k
      have := w.property k
      omega
    refine ⟨⟨k, digits n w k, d⟩, Subtype.ext (Subtype.ext (funext fun l => ?_))⟩
    by_cases hl : l = k
    · subst l
      simp only [changeAt, put, ite_true]
      exact Int.toNat_of_nonneg (w.property k).1
    · simpa [changeAt, put, hl] using eq l hl

private lemma count_alternative (v : IntegerVectors n) (k : Index n) :
    Nat.card (Alternative v k) = 2 * k.val := by
  unfold Alternative
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun x => x = digits n v k),
    Fintype.card_subtype_eq, Fintype.card_fin, Nat.add_sub_cancel]

private lemma degree (v : IntegerVectors n) :
    Nat.card {w // OneEntry n v w} = (n - 1) * (n - 2) := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (change_bijective v)), Nat.card_sigma]
  simp only [count_alternative]
  rw [Fin.sum_univ_eq_sum_range (fun k => 2 * k), ← Finset.mul_sum, mul_comm]
  exact Finset.sum_range_id_mul_two (n - 1)

private lemma connected (e : IntegerVectors n ≃ Topology n)
    (he : ∀ v T, e v = T ↔ Encodes n v T) (v w : IntegerVectors n) :
    Relation.ReflTransGen (RegraftLike n) (e v) (e w) := by
  suffices step : ∀ m : ℕ, m ≤ n - 1 → ∃ u : IntegerVectors n,
      Relation.ReflTransGen (RegraftLike n) (e v) (e u) ∧
        ∀ k : Index n, k.val < m → u.val k = w.val k by
    obtain ⟨u, h, hu⟩ := step (n - 1) le_rfl
    rwa [show u = w from Subtype.ext (funext fun k => hu k k.isLt)] at h
  intro m
  induction m with
  | zero => exact fun _ => ⟨v, .refl, by intros; omega⟩
  | succ m ih =>
    intro hm
    obtain ⟨u, h, hu⟩ := ih (by omega)
    let k : Index n := ⟨m, hm⟩
    by_cases eq : u.val k = w.val k
    · refine ⟨u, h, fun l hl => ?_⟩
      by_cases el : l.val = m
      · rwa [show l = k from Fin.ext el]
      · exact hu l (by omega)
    let z := put u k (w.val k) (w.property k)
    have hz : z.val k = w.val k := by simp [z, put]
    have hu' (l : Index n) (hl : l ≠ k) : u.val l = z.val l := by simp [z, put, hl]
    refine ⟨z, h.tail ((moves e he u z).mpr ⟨k, by rwa [hz], hu'⟩), fun l hl => ?_⟩
    by_cases el : l = k
    · rwa [el]
    have : l.val ≠ m := fun e => el (Fin.ext e)
    rw [← hu' l el, hu l (by omega)]

private lemma birth_lt (n : ℕ) (hn : 3 ≤ n) : (n - 1).factorial < (2 * n - 3)‼ := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [show m + 1 - 1 = m - 1 + 1 by omega, Nat.factorial_succ,
      show 2 * (m + 1) - 3 = 2 * m - 3 + 2 by omega, Nat.doubleFactorial_add_two]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega))
      (Nat.mul_lt_mul_of_pos_left ih (by omega))

end

/-- The Phylo2Vec construction is a bijection from bounded integer vectors to rooted
binary topologies with unordered children and leaves `0,…,n-1`, for `n ≥ 2`.
Its first coordinate is zero, and its cardinality is the product of the odd numbers
`1,…,2n-3`, equivalently `(2n-3)!!`. Restricting to pendant attachments gives exactly
the birth-process subclass and `(n-1)!` trees; the subclass is proper for `n ≥ 3`,
while both spaces are singletons for `n = 2`.

Single-entry changes are exactly the insertion-based `RegraftLike` moves. Each tree has
`(n-1)(n-2) ≤ n²` distinct such neighbors, and these moves connect the tree space. "Ordered" in the
birth-process terminology does not distinguish left and right children, and `RegraftLike` specifies
replay of later labels without asserting standard rooted SPR distance one.

Sources: M. J. Penn et al., "Phylo2Vec: A Vector Representation for Binary Trees", Systematic
Biology 74(2) (2025), 250, Equations (1)–(2), Figure 2b, Appendix Lemma 1 and Appendix "Number of
moves", https://doi.org/10.1093/sysbio/syae030; J. Felsenstein, "The number of evolutionary trees",
Systematic Zoology 27(1) (1978), 27–33, https://doi.org/10.2307/2412810. -/
public theorem phylo2Vec_bijection (n : ℕ) (hn : 2 ≤ n) :
  ∃ f : IntegerVectors n → RootedBinaryTree (Finset.range n),
    (∀ v T, f v = T ↔ Encodes n v T) ∧
    Function.Bijective f ∧
    (∀ v : IntegerVectors n, ∀ k : Fin (n - 1), k.val = 0 → v.val k = 0) ∧
    Nat.card (IntegerVectors n) = ∏ k ∈ Finset.range (n - 1), (2 * k + 1) ∧
    (∏ k ∈ Finset.range (n - 1), (2 * k + 1)) = (2 * n - 3)‼ ∧
    Nat.card (RootedBinaryTree (Finset.range n)) = (2 * n - 3)‼ ∧
    (∀ v : IntegerVectors n, BirthTree n (f v) ↔ ∀ k, v.val k ≤ (k.val : ℤ)) ∧
    Nat.card (BirthVectors n) = (n - 1).factorial ∧
    Nat.card {T : RootedBinaryTree (Finset.range n) // BirthTree n T} =
      (n - 1).factorial ∧
    (3 ≤ n → (n - 1).factorial < (2 * n - 3)‼ ∧
      ¬ Function.Surjective (fun v : BirthVectors n => f v.val)) ∧
    (n = 2 → Nat.card (IntegerVectors n) = 1 ∧ Nat.card (BirthVectors n) = 1 ∧
      Nat.card (RootedBinaryTree (Finset.range n)) = 1 ∧
      Nat.card {T : RootedBinaryTree (Finset.range n) // BirthTree n T} = 1) ∧
    (∀ v w, RegraftLike n (f v) (f w) ↔ OneEntry n v w) ∧
    (∀ T : RootedBinaryTree (Finset.range n),
      Nat.card {U : RootedBinaryTree (Finset.range n) // RegraftLike n T U} =
        (n - 1) * (n - 2)) ∧
    (n - 1) * (n - 2) ≤ n ^ 2 ∧
    (∀ T U : RootedBinaryTree (Finset.range n),
      Relation.ReflTransGen (RegraftLike n) T U)
    := by
  obtain ⟨e, he⟩ := coding n hn
  let births : BirthVectors n ≃ {T : Topology n // BirthTree n T} :=
    e.subtypeEquiv fun v => (birth_iff e he v).symm
  have hb : Nat.card {T : Topology n // BirthTree n T} = (n - 1).factorial :=
    (Nat.card_congr births).symm.trans (count_birth n)
  refine ⟨e, he, e.bijective, first_zero, count_vec n, odd_prod n hn, count_top n hn,
    birth_iff e he, count_birth n, hb, ?_, ?_, moves e he, ?_, ?_, ?_⟩
  · intro h3
    have lt := birth_lt n h3
    refine ⟨lt, fun h => ?_⟩
    have finiteBirth : Finite (BirthVectors n) := Finite.of_injective _ (birthDigits n).injective
    have hle := Nat.card_le_card_of_surjective _ h
    rw [count_top n hn, count_birth] at hle
    exact lt.not_ge hle
  · rintro rfl
    rw [count_vec, odd_prod 2 le_rfl, count_birth, count_top 2 le_rfl, hb]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · intro T
    obtain ⟨v, rfl⟩ := e.surjective T
    let neighbors : {w // OneEntry n v w} ≃ {U // RegraftLike n (e v) U} :=
      e.subtypeEquiv fun w => (moves e he v w).symm
    exact (Nat.card_congr neighbors).symm.trans (degree v)
  · rw [sq]
    exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  · intro T U
    obtain ⟨v, rfl⟩ := e.surjective T
    obtain ⟨w, rfl⟩ := e.surjective U
    exact connected e he v w

end WantedExt.Biology.Phylo2VecWanted
