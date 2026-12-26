/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.FitchUnionNodes
public import Domains.Biology.Phylogenetics.PersistentCharacters
public import Domains.Biology.Phylogenetics.SackinIndex

/-!
# Persistent characters and the Sackin index

Wicke and Fischer characterize the persistent binary characters of a rooted binary phylogenetic
tree through the first phase of Fitch's algorithm (Theorem 1, p. 8), and count them through the
Sackin index of the tree (Theorem 2, p. 16). This module states and proves their results
(Theorem 1 and Remark 1, p. 8; Proposition 1, p. 10; Theorem 2, p. 16; Corollary 2, p. 20;
Remark 3, p. 21; Proposition 2, p. 22), the criterion of Theorem 1, part 3 with its vertex $u$
left out of its condition on the vertices that are not at or below $v$, for the persistent
characters (`IsPersistent`) and their number (`persistentCount`) of
`Domains.Biology.Phylogenetics.PersistentCharacters`, with the Fitch sets (`fitchSetAt`) and union
nodes (`fitchUnionNodes`) of `Domains.Biology.Phylogenetics.FitchUnionNodes` and the Sackin index
of `Domains.Biology.Phylogenetics.SackinIndex`.

## Main definitions

* `toRootedTreeRep`: the rooted tree of a planar binary tree, as a representative for the
  Sackin index.

## Main results

* `sackinIndex_toRootedTreeRep`: the Sackin index of the rooted tree of a planar binary tree is
  the sum of the depths of its leaves.
* `persistentCount_sackinIndex`: characters of Fitch parsimony score above `2` are not persistent
  and characters of score at most `1` are; a character of score `2` is persistent exactly when
  one of its two union nodes is an ancestor, but not the parent, of the other and the Fitch sets
  of the remaining nodes take the values stated there; every persistent character has exactly one
  persistent extension with the fewest changes; on a tree with `n` taxa and Sackin index `S(T)`,
  `2 S(T) - 2 n + 4` characters are persistent, and for `n ≥ 2` exactly `2 S(T) - 6 n + 8` of
  them have score `2`; the number of persistent characters increases strictly with the Sackin
  index; the caterpillars have the largest Sackin index, and they are the trees with
  `n ^ 2 - n + 2` persistent characters; and the number of persistent characters lies between
  `2 n k - 2 ^ (k + 1) + 4` and `n ^ 2 - n + 2`, where `k = ⌈log₂ n⌉`.

## References

* [K. Wicke and M. Fischer, *Combinatorial views on persistent characters in
  phylogenetics*][wicke2020persistent]
-/

public section

namespace Domains.Biology.Phylogenetics.PersistentCharacters

open Cslib.Bioinformatics.Phylogenetics FelsensteinPruning Parsimony
open MathlibExt.Biology.Phylogenetics.TreeCount
open MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree (nodes leafNodes)
open WantedExt.Biology.PairwiseHomoplasyWanted (unitTree)
open Domains.Biology.Phylogenetics.FitchUnionNodes

variable {N : ℕ}

/-! ### Realizations at a node -/

private theorem forall_leaves_node {l r : PlaneTree (Fin N)} {P : Fin N → Prop} :
    (∀ a ∈ (PlaneTree.node l r).leaves, P a) ↔ (∀ a ∈ l.leaves, P a) ∧ ∀ a ∈ r.leaves, P a := by
  simp only [PlaneTree.leaves, Multiset.mem_add]
  exact ⟨fun h => ⟨fun a ha => h a (Or.inl ha), fun a ha => h a (Or.inr ha)⟩,
    fun h a ha => ha.elim (h.1 a) (h.2 a)⟩

private theorem forall_nodes_node {l r : PlaneTree (Fin N)} {P : List Bool → Prop} :
    (∀ y ∈ (PlaneTree.node l r).nodes, P y) ↔
      P [] ∧ (∀ y ∈ l.nodes, P (false :: y)) ∧ ∀ y ∈ r.nodes, P (true :: y) := by
  simp only [PlaneTree.nodes, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  constructor
  · intro h
    exact ⟨h [] (Or.inl rfl), fun y hy => h _ (Or.inr (Or.inl ⟨y, hy, rfl⟩)),
      fun y hy => h _ (Or.inr (Or.inr ⟨y, hy, rfl⟩))⟩
  · rintro ⟨h₀, hl, hr⟩ y (rfl | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    exacts [h₀, hl y hy, hr y hy]

private theorem nil_mem_nodes {α : Type*} (t : PlaneTree α) : [] ∈ nodes t :=
  PlaneTree.mem_nodes_iff.mpr (by cases t <;> rfl)

-- The first phase of Fitch's algorithm on a leaf and on a node.
private theorem fitch_unitTree_leaf (f : Fin N → Bool) (a : Fin N) :
    fitch f (unitTree (S := Bool) (.leaf a)) = ({f a}, 0) :=
  rfl

private theorem fitch_unitTree_node (f : Fin N → Bool) (l r : PlaneTree (Fin N)) :
    fitch f (unitTree (S := Bool) (.node l r)) =
      if ((fitch f (unitTree (S := Bool) l)).1 ∩
          (fitch f (unitTree (S := Bool) r)).1).Nonempty then
        ((fitch f (unitTree (S := Bool) l)).1 ∩ (fitch f (unitTree (S := Bool) r)).1,
          (fitch f (unitTree (S := Bool) l)).2 + (fitch f (unitTree (S := Bool) r)).2)
      else
        ((fitch f (unitTree (S := Bool) l)).1 ∪ (fitch f (unitTree (S := Bool) r)).1,
          (fitch f (unitTree (S := Bool) l)).2 + (fitch f (unitTree (S := Bool) r)).2 + 1) :=
  rfl

/-! ### Fitch sets of constant characters -/

private theorem fitch_of_const (f : Fin N → Bool) (c : Bool) :
    ∀ t : PlaneTree (Fin N), (∀ a ∈ t.leaves, f a = c) →
      fitch f (unitTree (S := Bool) t) = ({c}, 0)
  | .leaf a, h => by
    rw [fitch_unitTree_leaf, h a (by simp [PlaneTree.leaves])]
  | .node l r, h => by
    rw [forall_leaves_node] at h
    rw [fitch_unitTree_node, fitch_of_const f c l h.1, fitch_of_const f c r h.2]
    simp

private theorem const_of_score_zero (f : Fin N → Bool) :
    ∀ t : PlaneTree (Fin N), (fitch f (unitTree (S := Bool) t)).2 = 0 →
      ∃ c, (fitch f (unitTree (S := Bool) t)).1 = {c} ∧ ∀ a ∈ t.leaves, f a = c
  | .leaf a, _ => ⟨f a, rfl, fun b hb => by rw [Multiset.mem_singleton.mp hb]⟩
  | .node l r, h => by
    rw [fitch_unitTree_node] at h ⊢
    split_ifs at h ⊢ with hne
    change (fitch f (unitTree (S := Bool) l)).2 + (fitch f (unitTree (S := Bool) r)).2 = 0 at h
    obtain ⟨c₁, h₁, hc₁⟩ := const_of_score_zero f l (by omega)
    obtain ⟨c₂, h₂, hc₂⟩ := const_of_score_zero f r (by omega)
    rw [h₁, h₂] at hne ⊢
    obtain rfl : c₁ = c₂ := by
      revert hne
      cases c₁ <;> cases c₂ <;> decide
    exact ⟨c₁, by simp, forall_leaves_node.2 ⟨hc₁, hc₂⟩⟩

private theorem fitchSetAt_of_const (f : Fin N → Bool) (c : Bool) :
    ∀ t : PlaneTree (Fin N), (∀ a ∈ t.leaves, f a = c) → ∀ y ∈ t.nodes, fitchSetAt f t y = {c}
  | t, h, [], _ => by rw [fitchSetAt_nil, fitch_of_const f c t h]
  | .leaf _, _, _ :: _, hy => by simp [PlaneTree.nodes] at hy
  | .node l r, h, b :: y, hy => by
    rw [forall_leaves_node] at h
    rw [fitchSetAt_cons]
    cases b
    · exact fitchSetAt_of_const f c l h.1 y (by simpa [PlaneTree.nodes] using hy)
    · exact fitchSetAt_of_const f c r h.2 y (by simpa [PlaneTree.nodes] using hy)

private theorem bool_mem_union_of_disjoint :
    ∀ A B : Finset Bool, A.Nonempty → B.Nonempty → Disjoint A B → ∀ c, c ∈ A ∪ B := by
  decide

private theorem eq_singleton_of_disjoint :
    ∀ (A : Finset Bool) (c : Bool), A.Nonempty → Disjoint A {c} → A = {!c} := by
  decide

/-- With a union node at its root, a tree has both states in its root's Fitch set. -/
private theorem mem_fitch_of_nil_mem {f : Fin N → Bool} {t : PlaneTree (Fin N)}
    (h : [] ∈ fitchUnionNodes f t) (c : Bool) : c ∈ (fitch f (unitTree (S := Bool) t)).1 := by
  cases t with
  | leaf a => simp [fitchUnionNodes_leaf] at h
  | node l r =>
    have hd := (nil_mem_fitchUnionNodes f l r).1 h
    have hne : ¬ ((fitch f (unitTree (S := Bool) l)).1 ∩
        (fitch f (unitTree (S := Bool) r)).1).Nonempty :=
      Finset.not_nonempty_iff_eq_empty.mpr (Finset.disjoint_iff_inter_eq_empty.mp hd)
    rw [fitch_unitTree_node]
    simp only [hne, ↓reduceIte]
    exact bool_mem_union_of_disjoint _ _ (fitch_nonempty f l) (fitch_nonempty f r) hd c

private theorem fitchSetAt_nil_node {f : Fin N → Bool} {l r : PlaneTree (Fin N)}
    (h : ¬ Disjoint (fitch f (unitTree (S := Bool) l)).1 (fitch f (unitTree (S := Bool) r)).1) :
    fitchSetAt f (.node l r) [] =
      (fitch f (unitTree (S := Bool) l)).1 ∩ (fitch f (unitTree (S := Bool) r)).1 := by
  rw [fitchSetAt_nil, fitch_unitTree_node]
  simp only [Finset.not_disjoint_iff_nonempty_inter.mp h, ↓reduceIte]

private theorem mem_fitchUnionNodes_child {f : Fin N → Bool} {l r : PlaneTree (Fin N)}
    {U : Finset (List Bool)} (hU : fitchUnionNodes f (.node l r) = U) (b : Bool)
    (p : List Bool) : p ∈ fitchUnionNodes f (cond b r l) ↔ b :: p ∈ U := by
  rw [← hU, cons_mem_fitchUnionNodes]

/-- From a parent in state `1`, a character realized with no change `0 → 1` and at most one change
`1 → 0` puts every leaf in state `0` or has `1` in its root's Fitch set. -/
private theorem true_mem_fitch_of_achievable (f : Fin N → Bool) :
    ∀ t : PlaneTree (Fin N), Achievable t true 0 1 f →
      (∀ a ∈ t.leaves, f a = false) ∨ true ∈ (fitch f (unitTree (S := Bool) t)).1
  | .leaf a, _ => by
    cases h : f a
    · exact Or.inl fun b hb => by rw [Multiset.mem_singleton.mp hb, h]
    · exact Or.inr (by rw [fitch_unitTree_leaf, h]; simp)
  | .node l r, h => by
    rw [achievable_node_down] at h
    rcases h with ⟨hl, hr⟩ | ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact Or.inl (forall_leaves_node.2 ⟨hl, hr⟩)
    · right
      rw [fitch_unitTree_node, fitch_of_const f true r hr]
      rcases true_mem_fitch_of_achievable f l hl with hl' | hl'
      · rw [fitch_of_const f false l hl']
        simp
      · split_ifs <;> simp [hl']
    · right
      rw [fitch_unitTree_node, fitch_of_const f true l hl]
      rcases true_mem_fitch_of_achievable f r hr with hr' | hr'
      · rw [fitch_of_const f false r hr']
        simp
      · split_ifs <;> simp [hr']

/-- From a parent in state `0`, a character realized with at most one change `0 → 1` and no change
`1 → 0` puts every leaf in state `1` or has `0` in its root's Fitch set. -/
private theorem false_mem_fitch_of_achievable (f : Fin N → Bool) :
    ∀ t : PlaneTree (Fin N), Achievable t false 1 0 f →
      (∀ a ∈ t.leaves, f a = true) ∨ false ∈ (fitch f (unitTree (S := Bool) t)).1
  | .leaf a, _ => by
    cases h : f a
    · exact Or.inr (by rw [fitch_unitTree_leaf, h]; simp)
    · exact Or.inl fun b hb => by rw [Multiset.mem_singleton.mp hb, h]
  | .node l r, h => by
    rw [achievable_node] at h
    obtain ⟨s, u₁, u₂, d₁, d₂, hu, hd, hl, hr⟩ := h
    cases s
    · simp only [Bool.false_eq_true, and_false, ↓reduceIte, zero_add] at hu hd
      right
      rw [fitch_unitTree_node]
      rcases Nat.eq_zero_or_pos u₁ with h0 | h0
      · rw [fitch_of_const f false l ((achievable_false_zero_iff f l d₁).1 (h0 ▸ hl))]
        rcases false_mem_fitch_of_achievable f r (hr.mono (by omega) (by omega)) with hr' | hr'
        · rw [fitch_of_const f true r hr']
          simp
        · split_ifs <;> simp [hr']
      · rw [fitch_of_const f false r
          ((achievable_false_zero_iff f r d₂).1 (hr.mono (by omega) le_rfl))]
        rcases false_mem_fitch_of_achievable f l (hl.mono (by omega) (by omega)) with hl' | hl'
        · rw [fitch_of_const f true l hl']
          simp
        · split_ifs <;> simp [hl']
    · simp only [and_self, ↓reduceIte, Bool.false_eq_true] at hu hd
      exact Or.inl (forall_leaves_node.2
        ⟨(achievable_true_zero_iff f l u₁).1 (hl.mono le_rfl (by omega)),
          (achievable_true_zero_iff f r u₂).1 (hr.mono le_rfl (by omega))⟩)

private theorem not_const_of_score_ne_zero {f : Fin N → Bool} {t : PlaneTree (Fin N)}
    (h : (fitch f (unitTree (S := Bool) t)).2 ≠ 0) (c : Bool) : ¬ ∀ a ∈ t.leaves, f a = c :=
  fun hc => h (by rw [fitch_of_const f c t hc])

/-! ### The criterion for parsimony score two -/

/-- With exactly one union node `w`, a character is realized from a parent in state `1` with no
change `0 → 1` and at most one change `1 → 0` exactly when every node that is not at or below `w`
has the Fitch set `{1}`. -/
private theorem achievable_true_iff_fitchSetAt (f : Fin N → Bool) :
    ∀ (t : PlaneTree (Fin N)) (w : List Bool), fitchUnionNodes f t = {w} →
      (Achievable t true 0 1 f ↔ ∀ y ∈ t.nodes, ¬ w <+: y → fitchSetAt f t y = {true})
  | .leaf a, w, hU => by
    rw [fitchUnionNodes_leaf] at hU
    exact ((Finset.singleton_nonempty w).ne_empty hU.symm).elim
  | .node l r, [], hU => by
    have hroot := (nil_mem_fitchUnionNodes f l r).1 (by simp [hU])
    have hl : fitchUnionNodes f l = ∅ := Finset.eq_empty_of_forall_notMem fun p hp => by
      simpa using (mem_fitchUnionNodes_child hU false p).1 hp
    have hr : fitchUnionNodes f r = ∅ := Finset.eq_empty_of_forall_notMem fun p hp => by
      simpa using (mem_fitchUnionNodes_child hU true p).1 hp
    obtain ⟨c₁, h₁, hc₁⟩ := const_of_score_zero f l (by
      rw [fitch_score_eq_card_fitchUnionNodes, hl, Finset.card_empty])
    obtain ⟨c₂, h₂, hc₂⟩ := const_of_score_zero f r (by
      rw [fitch_score_eq_card_fitchUnionNodes, hr, Finset.card_empty])
    rw [h₁, h₂, Finset.disjoint_singleton] at hroot
    simp only [List.nil_prefix, not_true_eq_false, false_implies, implies_true, iff_true]
    rw [achievable_node_down]
    cases c₁ <;> cases c₂ <;> simp only [ne_eq, not_true_eq_false] at hroot
    · exact Or.inr (Or.inl ⟨achievable_true_of_const_false hc₁, hc₂⟩)
    · exact Or.inr (Or.inr ⟨hc₁, achievable_true_of_const_false hc₂⟩)
  | .node l r, false :: w, hU => by
    have hroot : ¬ Disjoint (fitch f (unitTree (S := Bool) l)).1
        (fitch f (unitTree (S := Bool) r)).1 := fun h => by
      simpa [hU] using (nil_mem_fitchUnionNodes f l r).2 h
    have hl : fitchUnionNodes f l = {w} := Finset.ext fun p => by
      simpa using mem_fitchUnionNodes_child hU false p
    have hr : fitchUnionNodes f r = ∅ := Finset.eq_empty_of_forall_notMem fun p hp => by
      simpa using (mem_fitchUnionNodes_child hU true p).1 hp
    have hnc := not_const_of_score_ne_zero (f := f) (t := l) (by
      rw [fitch_score_eq_card_fitchUnionNodes, hl, Finset.card_singleton]; decide)
    obtain ⟨c, hcA, hc⟩ := const_of_score_zero f r (by
      rw [fitch_score_eq_card_fitchUnionNodes, hr, Finset.card_empty])
    have ih := achievable_true_iff_fitchSetAt f l w hl
    rw [achievable_node_down, forall_nodes_node]
    simp only [List.prefix_nil, reduceCtorEq, not_false_eq_true, List.cons_prefix_cons, true_and,
      Bool.false_eq_true, false_and, true_implies, fitchSetAt_cons, Bool.cond_false,
      Bool.cond_true]
    rw [← ih, fitchSetAt_nil_node hroot]
    constructor
    · rintro (⟨hl0, -⟩ | ⟨hA, hr1⟩ | ⟨hl1, -⟩)
      · exact absurd hl0 (hnc false)
      · refine ⟨?_, hA, fitchSetAt_of_const f true r hr1⟩
        rw [fitch_of_const f true r hr1]
        rcases true_mem_fitch_of_achievable f l hA with h0 | h0
        · exact absurd h0 (hnc false)
        · exact Finset.inter_singleton_of_mem h0
      · exact absurd hl1 (hnc true)
    · rintro ⟨-, hA, hr1⟩
      have := hr1 [] (nil_mem_nodes r)
      rw [fitchSetAt_nil, hcA, Finset.singleton_inj] at this
      subst this
      exact Or.inr (Or.inl ⟨hA, hc⟩)
  | .node l r, true :: w, hU => by
    have hroot : ¬ Disjoint (fitch f (unitTree (S := Bool) l)).1
        (fitch f (unitTree (S := Bool) r)).1 := fun h => by
      simpa [hU] using (nil_mem_fitchUnionNodes f l r).2 h
    have hr : fitchUnionNodes f r = {w} := Finset.ext fun p => by
      simpa using mem_fitchUnionNodes_child hU true p
    have hl : fitchUnionNodes f l = ∅ := Finset.eq_empty_of_forall_notMem fun p hp => by
      simpa using (mem_fitchUnionNodes_child hU false p).1 hp
    have hnc := not_const_of_score_ne_zero (f := f) (t := r) (by
      rw [fitch_score_eq_card_fitchUnionNodes, hr, Finset.card_singleton]; decide)
    obtain ⟨c, hcA, hc⟩ := const_of_score_zero f l (by
      rw [fitch_score_eq_card_fitchUnionNodes, hl, Finset.card_empty])
    have ih := achievable_true_iff_fitchSetAt f r w hr
    rw [achievable_node_down, forall_nodes_node]
    simp only [List.prefix_nil, reduceCtorEq, not_false_eq_true, List.cons_prefix_cons, true_and,
      Bool.true_eq_false, false_and, true_implies, fitchSetAt_cons, Bool.cond_false,
      Bool.cond_true]
    rw [← ih, fitchSetAt_nil_node hroot]
    constructor
    · rintro (⟨-, hr0⟩ | ⟨-, hr1⟩ | ⟨hl1, hA⟩)
      · exact absurd hr0 (hnc false)
      · exact absurd hr1 (hnc true)
      · refine ⟨?_, fitchSetAt_of_const f true l hl1, hA⟩
        rw [fitch_of_const f true l hl1]
        rcases true_mem_fitch_of_achievable f r hA with h0 | h0
        · exact absurd h0 (hnc false)
        · rw [Finset.inter_comm]
          exact Finset.inter_singleton_of_mem h0
    · rintro ⟨-, hl1, hA⟩
      have := hl1 [] (nil_mem_nodes l)
      rw [fitchSetAt_nil, hcA, Finset.singleton_inj] at this
      subst this
      exact Or.inr (Or.inr ⟨hc, hA⟩)

/-- The criterion for parsimony score two, for union nodes `u` and `w` with `u` an ancestor of
`w`, and `b` the direction from `u` towards `w`. -/
private theorem achievable_persistent_iff_fitchSetAt (f : Fin N → Bool) :
    ∀ (t : PlaneTree (Fin N)) (u w : List Bool) (b : Bool), fitchUnionNodes f t = {u, w} →
      u ++ [b] <+: w →
      (Achievable t false 1 1 f ↔ u ++ [b] ≠ w ∧
        (∀ y ∈ t.nodes, u ++ [b] <+: y → ¬ w <+: y → fitchSetAt f t y = {true}) ∧
        (∀ y ∈ t.nodes, ¬ u ++ [b] <+: y → y ≠ u → fitchSetAt f t y = {false}))
  | .leaf a, u, w, b, hU, _ => by
    rw [fitchUnionNodes_leaf] at hU
    exact absurd hU.symm (Finset.insert_ne_empty _ _)
  | .node l r, [], w, b, hU, hw => by
    obtain ⟨w₁, rfl⟩ : ∃ w₁, w = b :: w₁ := by
      obtain ⟨s, rfl⟩ := hw
      exact ⟨s, rfl⟩
    have hroot := (nil_mem_fitchUnionNodes f l r).1 (by simp [hU])
    cases b
    · have hl : fitchUnionNodes f l = {w₁} := Finset.ext fun p => by
        simpa using mem_fitchUnionNodes_child hU false p
      have hr : fitchUnionNodes f r = ∅ := Finset.eq_empty_of_forall_notMem fun p hp => by
        simpa using (mem_fitchUnionNodes_child hU true p).1 hp
      have hl1 : (fitch f (unitTree (S := Bool) l)).2 = 1 := by
        rw [fitch_score_eq_card_fitchUnionNodes, hl, Finset.card_singleton]
      have hnc := not_const_of_score_ne_zero (f := f) (t := l) (by omega)
      obtain ⟨c, hcA, hc⟩ := const_of_score_zero f r (by
        rw [fitch_score_eq_card_fitchUnionNodes, hr, Finset.card_empty])
      rw [achievable_node_persistent, forall_nodes_node, forall_nodes_node]
      simp only [List.nil_append, List.prefix_nil, reduceCtorEq, not_false_eq_true,
        List.cons_prefix_cons, true_and, Bool.false_eq_true, false_and, true_implies,
        false_implies, not_true_eq_false, implies_true, List.nil_prefix, ne_eq, List.cons.injEq,
        fitchSetAt_cons, Bool.cond_false, Bool.cond_true, and_true]
      rw [← achievable_true_iff_fitchSetAt f l w₁ hl]
      constructor
      · rintro (⟨hA, hr0⟩ | ⟨hl0, -⟩ | ⟨hA, hr1⟩ | ⟨hl1', -⟩)
        · rw [fitch_of_const f false r hr0] at hroot
          have hfl : false ∉ (fitch f (unitTree (S := Bool) l)).1 := fun h =>
            Finset.disjoint_left.mp hroot h (Finset.mem_singleton_self _)
          have hdown : Achievable l true 0 1 f := by
            rcases (fitch_le_one_iff f l).1 hl1.le with h1 | h1
            · rcases false_mem_fitch_of_achievable f l h1 with h2 | h2
              · exact absurd h2 (hnc true)
              · exact absurd h2 hfl
            · exact h1
          refine ⟨?_, hdown, fitchSetAt_of_const f false r hr0⟩
          rintro rfl
          exact hfl (mem_fitch_of_nil_mem (by simp [hl]) false)
        · exact absurd hl0 (hnc false)
        · rw [fitch_of_const f true r hr1] at hroot
          rcases true_mem_fitch_of_achievable f l hA with h2 | h2
          · exact absurd h2 (hnc false)
          · exact absurd (Finset.mem_singleton_self true) (Finset.disjoint_left.mp hroot h2)
        · exact absurd hl1' (hnc true)
      · rintro ⟨-, hA, hr0⟩
        have := hr0 [] (nil_mem_nodes r)
        rw [fitchSetAt_nil, hcA, Finset.singleton_inj] at this
        subst this
        exact Or.inl ⟨achievable_false_of_achievable_true hA, hc⟩
    · have hr : fitchUnionNodes f r = {w₁} := Finset.ext fun p => by
        simpa using mem_fitchUnionNodes_child hU true p
      have hl : fitchUnionNodes f l = ∅ := Finset.eq_empty_of_forall_notMem fun p hp => by
        simpa using (mem_fitchUnionNodes_child hU false p).1 hp
      have hr1 : (fitch f (unitTree (S := Bool) r)).2 = 1 := by
        rw [fitch_score_eq_card_fitchUnionNodes, hr, Finset.card_singleton]
      have hnc := not_const_of_score_ne_zero (f := f) (t := r) (by omega)
      obtain ⟨c, hcA, hc⟩ := const_of_score_zero f l (by
        rw [fitch_score_eq_card_fitchUnionNodes, hl, Finset.card_empty])
      rw [achievable_node_persistent, forall_nodes_node, forall_nodes_node]
      simp only [List.nil_append, List.prefix_nil, reduceCtorEq, not_false_eq_true,
        List.cons_prefix_cons, true_and, Bool.true_eq_false, false_and, true_implies,
        false_implies, not_true_eq_false, implies_true, List.nil_prefix, ne_eq, List.cons.injEq,
        fitchSetAt_cons, Bool.cond_false, Bool.cond_true, and_true]
      rw [← achievable_true_iff_fitchSetAt f r w₁ hr]
      constructor
      · rintro (⟨-, hr0⟩ | ⟨hl0, hA⟩ | ⟨-, hr1'⟩ | ⟨hl1, hA⟩)
        · exact absurd hr0 (hnc false)
        · rw [fitch_of_const f false l hl0] at hroot
          have hfr : false ∉ (fitch f (unitTree (S := Bool) r)).1 := fun h =>
            Finset.disjoint_left.mp hroot (Finset.mem_singleton_self _) h
          have hdown : Achievable r true 0 1 f := by
            rcases (fitch_le_one_iff f r).1 hr1.le with h1 | h1
            · rcases false_mem_fitch_of_achievable f r h1 with h2 | h2
              · exact absurd h2 (hnc true)
              · exact absurd h2 hfr
            · exact h1
          refine ⟨?_, hdown, fitchSetAt_of_const f false l hl0⟩
          rintro rfl
          exact hfr (mem_fitch_of_nil_mem (by simp [hr]) false)
        · exact absurd hr1' (hnc true)
        · rw [fitch_of_const f true l hl1] at hroot
          rcases true_mem_fitch_of_achievable f r hA with h2 | h2
          · exact absurd h2 (hnc false)
          · exact absurd h2 (Finset.disjoint_left.mp hroot (Finset.mem_singleton_self true))
      · rintro ⟨-, hA, hl0⟩
        have := hl0 [] (nil_mem_nodes l)
        rw [fitchSetAt_nil, hcA, Finset.singleton_inj] at this
        subst this
        exact Or.inr (Or.inl ⟨hc, achievable_false_of_achievable_true hA⟩)
  | .node l r, c :: u₁, w, b, hU, hw => by
    obtain ⟨w₁, rfl, hw₁⟩ : ∃ w₁, w = c :: w₁ ∧ u₁ ++ [b] <+: w₁ := by
      obtain ⟨s, rfl⟩ := hw
      exact ⟨u₁ ++ [b] ++ s, rfl, s, rfl⟩
    have hroot : ¬ Disjoint (fitch f (unitTree (S := Bool) l)).1
        (fitch f (unitTree (S := Bool) r)).1 := fun h => by
      simpa [hU] using (nil_mem_fitchUnionNodes f l r).2 h
    have hne : u₁ ≠ w₁ := by
      rintro rfl
      have := hw₁.length_le
      simp at this
    cases c
    · have hl : fitchUnionNodes f l = {u₁, w₁} := Finset.ext fun p => by
        simpa using mem_fitchUnionNodes_child hU false p
      have hr : fitchUnionNodes f r = ∅ := Finset.eq_empty_of_forall_notMem fun p hp => by
        simpa using (mem_fitchUnionNodes_child hU true p).1 hp
      have hl2 : (fitch f (unitTree (S := Bool) l)).2 = 2 := by
        rw [fitch_score_eq_card_fitchUnionNodes, hl, Finset.card_pair hne]
      have hnc := not_const_of_score_ne_zero (f := f) (t := l) (by omega)
      obtain ⟨c, hcA, hc⟩ := const_of_score_zero f r (by
        rw [fitch_score_eq_card_fitchUnionNodes, hr, Finset.card_empty])
      have ih := achievable_persistent_iff_fitchSetAt f l u₁ w₁ b hl hw₁
      rw [achievable_node_persistent, forall_nodes_node, forall_nodes_node]
      simp only [List.cons_append, List.prefix_nil, reduceCtorEq, not_false_eq_true,
        List.cons_prefix_cons, true_and, Bool.false_eq_true, Bool.true_eq_false, false_and,
        true_implies, false_implies, implies_true, ne_eq, List.cons.injEq, fitchSetAt_cons,
        Bool.cond_false, Bool.cond_true, and_true]
      rw [fitchSetAt_nil_node hroot]
      constructor
      · rintro (⟨hA, hr0⟩ | ⟨hl0, -⟩ | ⟨hA, -⟩ | ⟨hl1, -⟩)
        · obtain ⟨h1, h2, h3⟩ := ih.1 hA
          refine ⟨h1, h2, ?_, h3, fitchSetAt_of_const f false r hr0⟩
          rw [fitch_of_const f false r hr0]
          apply Finset.inter_singleton_of_mem
          rcases u₁ with _ | ⟨x, u₂⟩
          · exact mem_fitch_of_nil_mem (by simp [hl]) false
          · have := h3 [] (nil_mem_nodes l) (by simp) (by simp)
            rw [fitchSetAt_nil] at this
            simp [this]
        · exact absurd hl0 (hnc false)
        · exact absurd ((fitch_le_one_iff f l).2 (Or.inr hA)) (by omega)
        · exact absurd hl1 (hnc true)
      · rintro ⟨h1, h2, -, h3, hr0⟩
        have := hr0 [] (nil_mem_nodes r)
        rw [fitchSetAt_nil, hcA, Finset.singleton_inj] at this
        subst this
        exact Or.inl ⟨ih.2 ⟨h1, h2, h3⟩, hc⟩
    · have hr : fitchUnionNodes f r = {u₁, w₁} := Finset.ext fun p => by
        simpa using mem_fitchUnionNodes_child hU true p
      have hl : fitchUnionNodes f l = ∅ := Finset.eq_empty_of_forall_notMem fun p hp => by
        simpa using (mem_fitchUnionNodes_child hU false p).1 hp
      have hr2 : (fitch f (unitTree (S := Bool) r)).2 = 2 := by
        rw [fitch_score_eq_card_fitchUnionNodes, hr, Finset.card_pair hne]
      have hnc := not_const_of_score_ne_zero (f := f) (t := r) (by omega)
      obtain ⟨c, hcA, hc⟩ := const_of_score_zero f l (by
        rw [fitch_score_eq_card_fitchUnionNodes, hl, Finset.card_empty])
      have ih := achievable_persistent_iff_fitchSetAt f r u₁ w₁ b hr hw₁
      rw [achievable_node_persistent, forall_nodes_node, forall_nodes_node]
      simp only [List.cons_append, List.prefix_nil, reduceCtorEq, not_false_eq_true,
        List.cons_prefix_cons, true_and, Bool.false_eq_true, Bool.true_eq_false, false_and,
        true_implies, false_implies, implies_true, ne_eq, List.cons.injEq, fitchSetAt_cons,
        Bool.cond_false, Bool.cond_true]
      rw [fitchSetAt_nil_node hroot]
      constructor
      · rintro (⟨-, hr0⟩ | ⟨hl0, hA⟩ | ⟨-, hr1⟩ | ⟨-, hA⟩)
        · exact absurd hr0 (hnc false)
        · obtain ⟨h1, h2, h3⟩ := ih.1 hA
          refine ⟨h1, h2, ?_, fitchSetAt_of_const f false l hl0, h3⟩
          rw [fitch_of_const f false l hl0, Finset.inter_comm]
          apply Finset.inter_singleton_of_mem
          rcases u₁ with _ | ⟨x, u₂⟩
          · exact mem_fitch_of_nil_mem (by simp [hr]) false
          · have := h3 [] (nil_mem_nodes r) (by simp) (by simp)
            rw [fitchSetAt_nil] at this
            simp [this]
        · exact absurd hr1 (hnc true)
        · exact absurd ((fitch_le_one_iff f r).2 (Or.inr hA)) (by omega)
      · rintro ⟨h1, h2, -, hl0, h3⟩
        have := hl0 [] (nil_mem_nodes l)
        rw [fitchSetAt_nil, hcA, Finset.singleton_inj] at this
        subst this
        exact Or.inr (Or.inl ⟨hc, ih.2 ⟨h1, h2, h3⟩⟩)

/-- For a persistent character of parsimony score two, one of the two union nodes is an ancestor
of the other. -/
private theorem prefix_or_prefix_of_achievable (f : Fin N → Bool) :
    ∀ (t : PlaneTree (Fin N)) (u w : List Bool), fitchUnionNodes f t = {u, w} → u ≠ w →
      Achievable t false 1 1 f → u <+: w ∨ w <+: u
  | .leaf a, u, w, hU, _, _ => by
    rw [fitchUnionNodes_leaf] at hU
    exact absurd hU.symm (Finset.insert_ne_empty _ _)
  | .node l r, [], w, _, _, _ => Or.inl List.nil_prefix
  | .node l r, _ :: _, [], _, _, _ => Or.inr List.nil_prefix
  | .node l r, c :: u₁, c' :: w₁, hU, hne, h => by
    rw [achievable_node_persistent] at h
    by_cases hc : c = c'
    · subst hc
      have hne' : u₁ ≠ w₁ := fun h' => hne (h' ▸ rfl)
      cases c
      · have hl : fitchUnionNodes f l = {u₁, w₁} := Finset.ext fun p => by
          simpa using mem_fitchUnionNodes_child hU false p
        have hl2 : (fitch f (unitTree (S := Bool) l)).2 = 2 := by
          rw [fitch_score_eq_card_fitchUnionNodes, hl, Finset.card_pair hne']
        have hnc := not_const_of_score_ne_zero (f := f) (t := l) (by omega)
        rcases h with ⟨hA, -⟩ | ⟨hl0, -⟩ | ⟨hA, -⟩ | ⟨hl1, -⟩
        · simpa using prefix_or_prefix_of_achievable f l u₁ w₁ hl hne' hA
        · exact absurd hl0 (hnc false)
        · exact absurd ((fitch_le_one_iff f l).2 (Or.inr hA)) (by omega)
        · exact absurd hl1 (hnc true)
      · have hr : fitchUnionNodes f r = {u₁, w₁} := Finset.ext fun p => by
          simpa using mem_fitchUnionNodes_child hU true p
        have hr2 : (fitch f (unitTree (S := Bool) r)).2 = 2 := by
          rw [fitch_score_eq_card_fitchUnionNodes, hr, Finset.card_pair hne']
        have hnc := not_const_of_score_ne_zero (f := f) (t := r) (by omega)
        rcases h with ⟨-, hr0⟩ | ⟨-, hA⟩ | ⟨-, hr1⟩ | ⟨-, hA⟩
        · exact absurd hr0 (hnc false)
        · simpa using prefix_or_prefix_of_achievable f r u₁ w₁ hr hne' hA
        · exact absurd hr1 (hnc true)
        · exact absurd ((fitch_le_one_iff f r).2 (Or.inr hA)) (by omega)
    · have hlr : ∀ b, fitchUnionNodes f (cond b r l) = {if b = c then u₁ else w₁} := by
        intro b
        ext p
        rw [mem_fitchUnionNodes_child hU b p, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_singleton]
        cases b <;> cases c <;> cases c' <;> simp_all
      have hnc : ∀ b, ∀ c'', ¬ ∀ a ∈ (cond b r l).leaves, f a = c'' := fun b =>
        not_const_of_score_ne_zero (by
          rw [fitch_score_eq_card_fitchUnionNodes, hlr b, Finset.card_singleton]; decide)
      rcases h with ⟨-, hr0⟩ | ⟨hl0, -⟩ | ⟨-, hr1⟩ | ⟨hl1, -⟩
      · exact absurd hr0 (hnc true false)
      · exact absurd hl0 (hnc false false)
      · exact absurd hr1 (hnc true true)
      · exact absurd hl1 (hnc false true)

/-! ### Extensions with a given number of changes -/

/-- The labeling `(s, x)` of `t` agrees with `f` at the leaves and, from a parent in state `p`,
changes exactly `a` times `0 → 1` and exactly `b` times `1 → 0`, the edge from the parent
included. -/
private def Exact (t : PlaneTree (Fin N)) (p : Bool) (a b : ℕ) (f : Fin N → Bool) (s : Bool)
    (x : Labeling (unitTree (S := Bool) t)) : Prop :=
  Agrees f (unitTree t) s x ∧
    (if p = false ∧ s = true then 1 else 0) + transitions false true (unitTree t) s x = a ∧
    (if p = true ∧ s = false then 1 else 0) + transitions true false (unitTree t) s x = b

private theorem exact_node {l r : PlaneTree (Fin N)} {p : Bool} {a b : ℕ} {f : Fin N → Bool}
    {s s₁ s₂ : Bool} {x₁ : Labeling (unitTree (S := Bool) l)}
    {x₂ : Labeling (unitTree (S := Bool) r)} :
    Exact (.node l r) p a b f s ((s₁, x₁), (s₂, x₂)) ↔ ∃ a₁ a₂ b₁ b₂ : ℕ,
      (if p = false ∧ s = true then 1 else 0) + a₁ + a₂ = a ∧
      (if p = true ∧ s = false then 1 else 0) + b₁ + b₂ = b ∧
      Exact l s a₁ b₁ f s₁ x₁ ∧ Exact r s a₂ b₂ f s₂ x₂ := by
  constructor
  · rintro ⟨⟨h₁, h₂⟩, ha, hb⟩
    refine ⟨_, _, _, _, ?_, ?_, ⟨h₁, rfl, rfl⟩, ⟨h₂, rfl, rfl⟩⟩
    · simp only [transitions_unitTree_node] at ha
      omega
    · simp only [transitions_unitTree_node] at hb
      omega
  · rintro ⟨a₁, a₂, b₁, b₂, ha, hb, ⟨h₁, ha₁, hb₁⟩, ⟨h₂, ha₂, hb₂⟩⟩
    refine ⟨⟨h₁, h₂⟩, ?_, ?_⟩
    · simp only [transitions_unitTree_node]
      omega
    · simp only [transitions_unitTree_node]
      omega

private theorem exact_false_zero {t : PlaneTree (Fin N)} {b : ℕ} {f : Fin N → Bool} {s : Bool}
    {x : Labeling (unitTree (S := Bool) t)} (h : Exact t false 0 b f s x) :
    b = 0 ∧ s = false ∧ ∀ a ∈ t.leaves, f a = false := by
  obtain ⟨hx, ha, hb⟩ := h
  obtain rfl : s = false := by cases s <;> simp_all
  have h0 : transitions false true (unitTree (S := Bool) t) false x = 0 := by simpa using ha
  have h1 := transitions_back_eq_zero false (unitTree (S := Bool) t) x h0
  simp only [Bool.not_false] at h1
  simp only [Bool.false_eq_true, false_and, ↓reduceIte, zero_add] at hb
  exact ⟨by omega, rfl, (achievable_false_zero_iff f t 0).1
    ((achievable_iff _ _ _ _ _).2 ⟨false, x, hx, by simp [h0], by simp [h1]⟩)⟩

private theorem exact_true_zero {t : PlaneTree (Fin N)} {a : ℕ} {f : Fin N → Bool} {s : Bool}
    {x : Labeling (unitTree (S := Bool) t)} (h : Exact t true a 0 f s x) :
    a = 0 ∧ s = true ∧ ∀ c ∈ t.leaves, f c = true := by
  obtain ⟨hx, ha, hb⟩ := h
  obtain rfl : s = true := by cases s <;> simp_all
  have h0 : transitions true false (unitTree (S := Bool) t) true x = 0 := by simpa using hb
  have h1 := transitions_back_eq_zero true (unitTree (S := Bool) t) x h0
  simp only [Bool.not_true] at h1
  simp only [Bool.true_eq_false, false_and, ↓reduceIte, zero_add] at ha
  exact ⟨by omega, rfl, (achievable_true_zero_iff f t 0).1
    ((achievable_iff _ _ _ _ _).2 ⟨true, x, hx, by simp [h1], by simp [h0]⟩)⟩

private theorem const_of_exact_zero {t : PlaneTree (Fin N)} {p : Bool} {f : Fin N → Bool}
    {s : Bool} {x : Labeling (unitTree (S := Bool) t)} (h : Exact t p 0 0 f s x) :
    ∀ a ∈ t.leaves, f a = p := by
  cases p
  · exact (exact_false_zero h).2.2
  · exact (exact_true_zero h).2.2

private theorem const_false_true {f : Fin N → Bool} {t : PlaneTree (Fin N)}
    (h₀ : ∀ a ∈ t.leaves, f a = false) (h₁ : ∀ a ∈ t.leaves, f a = true) : False := by
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero t.leaves_ne_zero
  have := h₁ a ha
  rw [h₀ a ha] at this
  exact Bool.false_ne_true this

private theorem exact_down_node {l r : PlaneTree (Fin N)} {f : Fin N → Bool} {s s₁ s₂ : Bool}
    {x₁ : Labeling (unitTree (S := Bool) l)} {x₂ : Labeling (unitTree (S := Bool) r)}
    (h : Exact (.node l r) true 0 1 f s ((s₁, x₁), (s₂, x₂))) :
    (s = false ∧ Exact l false 0 0 f s₁ x₁ ∧ Exact r false 0 0 f s₂ x₂) ∨
      (s = true ∧ Exact l true 0 1 f s₁ x₁ ∧ Exact r true 0 0 f s₂ x₂) ∨
      (s = true ∧ Exact l true 0 0 f s₁ x₁ ∧ Exact r true 0 1 f s₂ x₂) := by
  obtain ⟨a₁, a₂, b₁, b₂, ha, hb, h₁, h₂⟩ := exact_node.1 h
  simp only [Bool.true_eq_false, false_and, ↓reduceIte, zero_add, true_and] at ha hb
  obtain rfl : a₁ = 0 := by omega
  obtain rfl : a₂ = 0 := by omega
  cases s
  · simp only [↓reduceIte] at hb
    obtain rfl : b₁ = 0 := by omega
    obtain rfl : b₂ = 0 := by omega
    exact Or.inl ⟨rfl, h₁, h₂⟩
  · simp only [Bool.true_eq_false, ↓reduceIte, zero_add] at hb
    rcases Nat.eq_zero_or_pos b₁ with h0 | h0
    · subst h0
      obtain rfl : b₂ = 1 := by omega
      exact Or.inr (Or.inr ⟨rfl, h₁, h₂⟩)
    · obtain rfl : b₁ = 1 := by omega
      obtain rfl : b₂ = 0 := by omega
      exact Or.inr (Or.inl ⟨rfl, h₁, h₂⟩)

private theorem exact_up_node {l r : PlaneTree (Fin N)} {f : Fin N → Bool} {s s₁ s₂ : Bool}
    {x₁ : Labeling (unitTree (S := Bool) l)} {x₂ : Labeling (unitTree (S := Bool) r)}
    (h : Exact (.node l r) false 1 0 f s ((s₁, x₁), (s₂, x₂))) :
    (s = true ∧ Exact l true 0 0 f s₁ x₁ ∧ Exact r true 0 0 f s₂ x₂) ∨
      (s = false ∧ Exact l false 1 0 f s₁ x₁ ∧ Exact r false 0 0 f s₂ x₂) ∨
      (s = false ∧ Exact l false 0 0 f s₁ x₁ ∧ Exact r false 1 0 f s₂ x₂) := by
  obtain ⟨a₁, a₂, b₁, b₂, ha, hb, h₁, h₂⟩ := exact_node.1 h
  simp only [Bool.false_eq_true, false_and, ↓reduceIte, zero_add, true_and] at ha hb
  obtain rfl : b₁ = 0 := by omega
  obtain rfl : b₂ = 0 := by omega
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at ha
    rcases Nat.eq_zero_or_pos a₁ with h0 | h0
    · subst h0
      obtain rfl : a₂ = 1 := by omega
      exact Or.inr (Or.inr ⟨rfl, h₁, h₂⟩)
    · obtain rfl : a₁ = 1 := by omega
      obtain rfl : a₂ = 0 := by omega
      exact Or.inr (Or.inl ⟨rfl, h₁, h₂⟩)
  · simp only [↓reduceIte] at ha
    obtain rfl : a₁ = 0 := by omega
    obtain rfl : a₂ = 0 := by omega
    exact Or.inl ⟨rfl, h₁, h₂⟩

private theorem exact_pers_node {l r : PlaneTree (Fin N)} {f : Fin N → Bool} {s s₁ s₂ : Bool}
    {x₁ : Labeling (unitTree (S := Bool) l)} {x₂ : Labeling (unitTree (S := Bool) r)}
    (h : Exact (.node l r) false 1 1 f s ((s₁, x₁), (s₂, x₂))) :
    (s = false ∧ Exact l false 1 1 f s₁ x₁ ∧ Exact r false 0 0 f s₂ x₂) ∨
      (s = false ∧ Exact l false 0 0 f s₁ x₁ ∧ Exact r false 1 1 f s₂ x₂) ∨
      (s = true ∧ Exact l true 0 1 f s₁ x₁ ∧ Exact r true 0 0 f s₂ x₂) ∨
      (s = true ∧ Exact l true 0 0 f s₁ x₁ ∧ Exact r true 0 1 f s₂ x₂) := by
  obtain ⟨a₁, a₂, b₁, b₂, ha, hb, h₁, h₂⟩ := exact_node.1 h
  simp only [Bool.false_eq_true, false_and, ↓reduceIte, zero_add, true_and] at ha hb
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at ha
    rcases Nat.eq_zero_or_pos a₁ with h0 | h0
    · subst h0
      obtain rfl := (exact_false_zero h₁).1
      obtain rfl : a₂ = 1 := by omega
      obtain rfl : b₂ = 1 := by omega
      exact Or.inr (Or.inl ⟨rfl, h₁, h₂⟩)
    · obtain rfl : a₁ = 1 := by omega
      obtain rfl : a₂ = 0 := by omega
      obtain rfl := (exact_false_zero h₂).1
      obtain rfl : b₁ = 1 := by omega
      exact Or.inl ⟨rfl, h₁, h₂⟩
  · simp only [↓reduceIte] at ha
    obtain rfl : a₁ = 0 := by omega
    obtain rfl : a₂ = 0 := by omega
    rcases Nat.eq_zero_or_pos b₁ with h0 | h0
    · subst h0
      obtain rfl : b₂ = 1 := by omega
      exact Or.inr (Or.inr (Or.inr ⟨rfl, h₁, h₂⟩))
    · obtain rfl : b₁ = 1 := by omega
      obtain rfl : b₂ = 0 := by omega
      exact Or.inr (Or.inr (Or.inl ⟨rfl, h₁, h₂⟩))

private theorem exact_down_not_const (f : Fin N → Bool) :
    ∀ (t : PlaneTree (Fin N)) (s : Bool) (x : Labeling (unitTree (S := Bool) t)),
      Exact t true 0 1 f s x → ¬ ∀ a ∈ t.leaves, f a = true
  | .leaf c, s, x, ⟨hx, ha, hb⟩, h => by
    change s = f c at hx
    subst hx
    have := h c (Multiset.mem_singleton_self c)
    rw [this] at hb
    simp at hb
  | .node l r, s, ⟨⟨s₁, x₁⟩, ⟨s₂, x₂⟩⟩, h, hc => by
    rw [forall_leaves_node] at hc
    rcases exact_down_node h with ⟨-, h₁, -⟩ | ⟨-, h₁, -⟩ | ⟨-, -, h₂⟩
    · exact const_false_true (const_of_exact_zero h₁) hc.1
    · exact exact_down_not_const f l s₁ x₁ h₁ hc.1
    · exact exact_down_not_const f r s₂ x₂ h₂ hc.2

private theorem exact_up_not_const (f : Fin N → Bool) :
    ∀ (t : PlaneTree (Fin N)) (s : Bool) (x : Labeling (unitTree (S := Bool) t)),
      Exact t false 1 0 f s x → ¬ ∀ a ∈ t.leaves, f a = false
  | .leaf c, s, x, ⟨hx, ha, hb⟩, h => by
    change s = f c at hx
    subst hx
    have := h c (Multiset.mem_singleton_self c)
    rw [this] at ha
    simp at ha
  | .node l r, s, ⟨⟨s₁, x₁⟩, ⟨s₂, x₂⟩⟩, h, hc => by
    rw [forall_leaves_node] at hc
    rcases exact_up_node h with ⟨-, h₁, -⟩ | ⟨-, h₁, -⟩ | ⟨-, -, h₂⟩
    · exact const_false_true hc.1 (const_of_exact_zero h₁)
    · exact exact_up_not_const f l s₁ x₁ h₁ hc.1
    · exact exact_up_not_const f r s₂ x₂ h₂ hc.2

private theorem exact_pers_not_const (f : Fin N → Bool) :
    ∀ (t : PlaneTree (Fin N)) (s : Bool) (x : Labeling (unitTree (S := Bool) t)),
      Exact t false 1 1 f s x →
        (¬ ∀ a ∈ t.leaves, f a = false) ∧ ¬ ∀ a ∈ t.leaves, f a = true
  | .leaf c, s, x, ⟨hx, ha, hb⟩ => by
    simp at hb
  | .node l r, s, ⟨⟨s₁, x₁⟩, ⟨s₂, x₂⟩⟩, h => by
    simp only [forall_leaves_node, not_and]
    rcases exact_pers_node h with ⟨-, h₁, h₂⟩ | ⟨-, h₁, h₂⟩ | ⟨-, h₁, h₂⟩ | ⟨-, h₁, h₂⟩
    · exact ⟨fun hl => absurd hl (exact_pers_not_const f l s₁ x₁ h₁).1,
        fun _ hr => const_false_true (const_of_exact_zero h₂) hr⟩
    · exact ⟨fun _ => (exact_pers_not_const f r s₂ x₂ h₂).1,
        fun hl => absurd (const_of_exact_zero h₁) fun h₀ => const_false_true h₀ hl⟩
    · exact ⟨fun _ hr => const_false_true hr (const_of_exact_zero h₂),
        fun hl => absurd hl (exact_down_not_const f l s₁ x₁ h₁)⟩
    · exact ⟨fun hl => absurd (const_of_exact_zero h₁) fun h₁' => const_false_true hl h₁',
        fun _ => exact_down_not_const f r s₂ x₂ h₂⟩

private theorem exact_zero_unique (f : Fin N → Bool) :
    ∀ (t : PlaneTree (Fin N)) (p s s' : Bool) (x x' : Labeling (unitTree (S := Bool) t)),
      Exact t p 0 0 f s x → Exact t p 0 0 f s' x' → (s, x) = (s', x')
  | .leaf c, p, s, s', x, x', h, h' => by
    have : s = s' := h.1.trans h'.1.symm
    subst this
    rfl
  | .node l r, p, s, s', ⟨⟨s₁, x₁⟩, ⟨s₂, x₂⟩⟩, ⟨⟨s₁', x₁'⟩, ⟨s₂', x₂'⟩⟩, h, h' => by
    obtain ⟨a₁, a₂, b₁, b₂, ha, hb, h₁, h₂⟩ := exact_node.1 h
    obtain ⟨a₁', a₂', b₁', b₂', ha', hb', h₁', h₂'⟩ := exact_node.1 h'
    have hs : s = p := by cases p <;> cases s <;> simp at ha hb ⊢
    have hs' : s' = p := by cases p <;> cases s' <;> simp at ha' hb' ⊢
    subst hs hs'
    obtain rfl : a₁ = 0 := by omega
    obtain rfl : a₂ = 0 := by omega
    obtain rfl : b₁ = 0 := by omega
    obtain rfl : b₂ = 0 := by omega
    obtain rfl : a₁' = 0 := by omega
    obtain rfl : a₂' = 0 := by omega
    obtain rfl : b₁' = 0 := by omega
    obtain rfl : b₂' = 0 := by omega
    have e₁ := exact_zero_unique f l _ s₁ s₁' x₁ x₁' h₁ h₁'
    have e₂ := exact_zero_unique f r _ s₂ s₂' x₂ x₂' h₂ h₂'
    cases e₁
    cases e₂
    rfl

private theorem exact_down_unique (f : Fin N → Bool) :
    ∀ (t : PlaneTree (Fin N)) (s s' : Bool) (x x' : Labeling (unitTree (S := Bool) t)),
      Exact t true 0 1 f s x → Exact t true 0 1 f s' x' → (s, x) = (s', x')
  | .leaf c, s, s', x, x', h, h' => by
    have : s = s' := h.1.trans h'.1.symm
    subst this
    rfl
  | .node l r, s, s', ⟨⟨s₁, x₁⟩, ⟨s₂, x₂⟩⟩, ⟨⟨s₁', x₁'⟩, ⟨s₂', x₂'⟩⟩, h, h' => by
    rcases exact_down_node h with ⟨rfl, h₁, h₂⟩ | ⟨rfl, h₁, h₂⟩ | ⟨rfl, h₁, h₂⟩ <;>
      rcases exact_down_node h' with ⟨rfl, h₁', h₂'⟩ | ⟨rfl, h₁', h₂'⟩ | ⟨rfl, h₁', h₂'⟩
    · cases exact_zero_unique f l _ _ _ _ _ h₁ h₁'
      cases exact_zero_unique f r _ _ _ _ _ h₂ h₂'
      rfl
    · exact (const_false_true (const_of_exact_zero h₂) (const_of_exact_zero h₂')).elim
    · exact (const_false_true (const_of_exact_zero h₁) (const_of_exact_zero h₁')).elim
    · exact (const_false_true (const_of_exact_zero h₂') (const_of_exact_zero h₂)).elim
    · cases exact_down_unique f l _ _ _ _ h₁ h₁'
      cases exact_zero_unique f r _ _ _ _ _ h₂ h₂'
      rfl
    · exact absurd (const_of_exact_zero h₁') (exact_down_not_const f l _ _ h₁)
    · exact (const_false_true (const_of_exact_zero h₁') (const_of_exact_zero h₁)).elim
    · exact absurd (const_of_exact_zero h₁) (exact_down_not_const f l _ _ h₁')
    · cases exact_zero_unique f l _ _ _ _ _ h₁ h₁'
      cases exact_down_unique f r _ _ _ _ h₂ h₂'
      rfl

private theorem exact_up_unique (f : Fin N → Bool) :
    ∀ (t : PlaneTree (Fin N)) (s s' : Bool) (x x' : Labeling (unitTree (S := Bool) t)),
      Exact t false 1 0 f s x → Exact t false 1 0 f s' x' → (s, x) = (s', x')
  | .leaf c, s, s', x, x', h, h' => by
    have : s = s' := h.1.trans h'.1.symm
    subst this
    rfl
  | .node l r, s, s', ⟨⟨s₁, x₁⟩, ⟨s₂, x₂⟩⟩, ⟨⟨s₁', x₁'⟩, ⟨s₂', x₂'⟩⟩, h, h' => by
    rcases exact_up_node h with ⟨rfl, h₁, h₂⟩ | ⟨rfl, h₁, h₂⟩ | ⟨rfl, h₁, h₂⟩ <;>
      rcases exact_up_node h' with ⟨rfl, h₁', h₂'⟩ | ⟨rfl, h₁', h₂'⟩ | ⟨rfl, h₁', h₂'⟩
    · cases exact_zero_unique f l _ _ _ _ _ h₁ h₁'
      cases exact_zero_unique f r _ _ _ _ _ h₂ h₂'
      rfl
    · exact (const_false_true (const_of_exact_zero h₂') (const_of_exact_zero h₂)).elim
    · exact (const_false_true (const_of_exact_zero h₁') (const_of_exact_zero h₁)).elim
    · exact (const_false_true (const_of_exact_zero h₂) (const_of_exact_zero h₂')).elim
    · cases exact_up_unique f l _ _ _ _ h₁ h₁'
      cases exact_zero_unique f r _ _ _ _ _ h₂ h₂'
      rfl
    · exact absurd (const_of_exact_zero h₁') (exact_up_not_const f l _ _ h₁)
    · exact (const_false_true (const_of_exact_zero h₁) (const_of_exact_zero h₁')).elim
    · exact absurd (const_of_exact_zero h₁) (exact_up_not_const f l _ _ h₁')
    · cases exact_zero_unique f l _ _ _ _ _ h₁ h₁'
      cases exact_up_unique f r _ _ _ _ h₂ h₂'
      rfl

private theorem exact_pers_unique (f : Fin N → Bool) :
    ∀ (t : PlaneTree (Fin N)) (s s' : Bool) (x x' : Labeling (unitTree (S := Bool) t)),
      Exact t false 1 1 f s x → Exact t false 1 1 f s' x' → (s, x) = (s', x')
  | .leaf c, s, s', x, x', h, _ => by
    obtain ⟨-, -, hb⟩ := h
    simp at hb
  | .node l r, s, s', ⟨⟨s₁, x₁⟩, ⟨s₂, x₂⟩⟩, ⟨⟨s₁', x₁'⟩, ⟨s₂', x₂'⟩⟩, h, h' => by
    rcases exact_pers_node h with ⟨rfl, h₁, h₂⟩ | ⟨rfl, h₁, h₂⟩ | ⟨rfl, h₁, h₂⟩ | ⟨rfl, h₁, h₂⟩ <;>
      rcases exact_pers_node h' with
        ⟨rfl, h₁', h₂'⟩ | ⟨rfl, h₁', h₂'⟩ | ⟨rfl, h₁', h₂'⟩ | ⟨rfl, h₁', h₂'⟩
    · cases exact_pers_unique f l _ _ _ _ h₁ h₁'
      cases exact_zero_unique f r _ _ _ _ _ h₂ h₂'
      rfl
    · exact absurd (const_of_exact_zero h₁') (exact_pers_not_const f l _ _ h₁).1
    · exact (const_false_true (const_of_exact_zero h₂) (const_of_exact_zero h₂')).elim
    · exact absurd (const_of_exact_zero h₁') (exact_pers_not_const f l _ _ h₁).2
    · exact absurd (const_of_exact_zero h₁) (exact_pers_not_const f l _ _ h₁').1
    · cases exact_zero_unique f l _ _ _ _ _ h₁ h₁'
      cases exact_pers_unique f r _ _ _ _ h₂ h₂'
      rfl
    · exact absurd (const_of_exact_zero h₂') (exact_pers_not_const f r _ _ h₂).2
    · exact (const_false_true (const_of_exact_zero h₁) (const_of_exact_zero h₁')).elim
    · exact (const_false_true (const_of_exact_zero h₂') (const_of_exact_zero h₂)).elim
    · exact absurd (const_of_exact_zero h₂) (exact_pers_not_const f r _ _ h₂').2
    · cases exact_down_unique f l _ _ _ _ h₁ h₁'
      cases exact_zero_unique f r _ _ _ _ _ h₂ h₂'
      rfl
    · exact absurd (const_of_exact_zero h₁') (exact_down_not_const f l _ _ h₁)
    · exact absurd (const_of_exact_zero h₁) (exact_pers_not_const f l _ _ h₁').2
    · exact (const_false_true (const_of_exact_zero h₁') (const_of_exact_zero h₁)).elim
    · exact absurd (const_of_exact_zero h₁) (exact_down_not_const f l _ _ h₁')
    · cases exact_zero_unique f l _ _ _ _ _ h₁ h₁'
      cases exact_down_unique f r _ _ _ _ h₂ h₂'
      rfl

private theorem exact_unique_of_le {t : PlaneTree (Fin N)} {f : Fin N → Bool} {a b : ℕ}
    (ha : a ≤ 1) (hb : b ≤ 1) {s s' : Bool} {x x' : Labeling (unitTree (S := Bool) t)}
    (h : Exact t false a b f s x) (h' : Exact t false a b f s' x') : (s, x) = (s', x') := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
  · exact exact_zero_unique f t false s s' x x' h h'
  · exact absurd (exact_false_zero h).1 one_ne_zero
  · exact exact_up_unique f t s s' x x' h h'
  · exact exact_pers_unique f t s s' x x' h h'

/-- A persistent character has exactly one persistent extension with the fewest changes. -/
private theorem existsUnique_minimal_extension (t : PlaneTree (Fin N)) (f : Fin N → Bool)
    (hf : IsPersistent f t) :
    let IsExtension : Bool × Labeling (unitTree (S := Bool) t) → Prop := fun e =>
      Agrees f (unitTree t) e.1 e.2 ∧
        (if e.1 then 1 else 0) + transitions false true (unitTree t) e.1 e.2 ≤ 1 ∧
        transitions true false (unitTree t) e.1 e.2 ≤ 1
    let changes : Bool × Labeling (unitTree (S := Bool) t) → ℕ := fun e =>
      (if e.1 then 1 else 0) + transitions false true (unitTree t) e.1 e.2 +
        transitions true false (unitTree t) e.1 e.2
    ∃! e, IsExtension e ∧ ∀ e', IsExtension e' → changes e ≤ changes e' := by
  intro IsExtension changes
  classical
  have hex : ∃ k, ∃ e, IsExtension e ∧ changes e = k := by
    obtain ⟨s, x, hx, hu, hd⟩ := (isPersistent_iff f t).1 hf
    exact ⟨_, (s, x), ⟨hx, hu, hd⟩, rfl⟩
  obtain ⟨e, he, hk⟩ := Nat.find_spec hex
  have hmin : ∀ e', IsExtension e' → changes e ≤ changes e' := fun e' he' =>
    hk ▸ Nat.find_min' hex ⟨e', he', rfl⟩
  refine ⟨e, ⟨he, hmin⟩, ?_⟩
  rintro e' ⟨he', hmin'⟩
  have heq : changes e' = changes e := le_antisymm (hmin' e he) (hmin e' he')
  obtain ⟨s, x⟩ := e
  obtain ⟨s', x'⟩ := e'
  obtain ⟨hx, hu, hd⟩ := he
  obtain ⟨hx', hu', hd'⟩ := he'
  simp only [changes] at heq
  have h : Exact t false ((if s then 1 else 0) + transitions false true (unitTree t) s x)
      (transitions true false (unitTree t) s x) f s x := by
    refine ⟨hx, ?_, ?_⟩ <;> cases s <;> simp
  have h' : Exact t false ((if s' then 1 else 0) + transitions false true (unitTree t) s' x')
      (transitions true false (unitTree t) s' x') f s' x' := by
    refine ⟨hx', ?_, ?_⟩ <;> cases s' <;> simp
  generalize (if s then 1 else 0) + transitions false true (unitTree t) s x = a at h hu heq
  generalize transitions true false (unitTree t) s x = b at h hd heq
  generalize (if s' then 1 else 0) + transitions false true (unitTree t) s' x' = a' at h' hu' heq
  generalize transitions true false (unitTree t) s' x' = b' at h' hd' heq
  have hab : b = 0 ∨ a = 1 := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0
      exact Or.inl (exact_false_zero h).1
    · exact Or.inr (by omega)
  have hab' : b' = 0 ∨ a' = 1 := by
    rcases Nat.eq_zero_or_pos a' with h0 | h0
    · subst h0
      exact Or.inl (exact_false_zero h').1
    · exact Or.inr (by omega)
  obtain rfl : a' = a := by omega
  obtain rfl : b' = b := by omega
  exact (exact_unique_of_le hu hd h h').symm

/-- The criterion for parsimony score two, with the two union nodes in either order. -/
private theorem isPersistent_iff_of_fitch_eq_two (t : PlaneTree (Fin N)) (f : Fin N → Bool)
    (u w : List Bool) (h2 : (fitch f (unitTree (S := Bool) t)).2 = 2)
    (hu : u ∈ fitchUnionNodes f t) (hw : w ∈ fitchUnionNodes f t) (huw : u ≠ w) :
    IsPersistent f t ↔ ∃ (u' w' : List Bool) (b : Bool),
      ((u' = u ∧ w' = w) ∨ (u' = w ∧ w' = u)) ∧ u' ++ [b] <+: w' ∧ u' ++ [b] ≠ w' ∧
      (∀ y ∈ t.nodes, u' ++ [b] <+: y → ¬ w' <+: y → fitchSetAt f t y = {true}) ∧
      (∀ y ∈ t.nodes, ¬ u' ++ [b] <+: y → y ≠ u' → fitchSetAt f t y = {false}) := by
  have hU : fitchUnionNodes f t = {u, w} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact hu
      · rw [Finset.mem_singleton.mp hp]
        exact hw
    · rw [← fitch_score_eq_card_fitchUnionNodes, h2, Finset.card_pair huw]
  have hstep : ∀ {p q : List Bool}, p <+: q → p ≠ q → ∃ b, p ++ [b] <+: q := by
    rintro p q ⟨r, rfl⟩ hne
    rcases r with _ | ⟨b, r⟩
    · simp at hne
    · exact ⟨b, r, by simp⟩
  rw [isPersistent_iff_achievable]
  constructor
  · intro h
    rcases prefix_or_prefix_of_achievable f t u w hU huw h with hp | hp
    · obtain ⟨b, hb⟩ := hstep hp huw
      exact ⟨u, w, b, Or.inl ⟨rfl, rfl⟩, hb,
        (achievable_persistent_iff_fitchSetAt f t u w b hU hb).1 h⟩
    · obtain ⟨b, hb⟩ := hstep hp huw.symm
      exact ⟨w, u, b, Or.inr ⟨rfl, rfl⟩, hb,
        (achievable_persistent_iff_fitchSetAt f t w u b (hU.trans (Finset.pair_comm u w)) hb).1 h⟩
  · rintro ⟨u', w', b, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hb, hcond⟩
    · exact (achievable_persistent_iff_fitchSetAt f t u' w' b hU hb).2 hcond
    · exact (achievable_persistent_iff_fitchSetAt f t u' w' b
        (hU.trans (Finset.pair_comm _ _)) hb).2 hcond

/-! ### Graphs given by parent pointers -/

-- Similar private helpers appear in `UnrootedBinaryTreeCount.lean` (`parGraph`),
-- `MatrixTree.lean` and `Cayley.lean`.

section ParentGraph

variable {V : Type*} {r : V} {par : V → V} {d : V → ℕ}

/-- The graph joining each vertex `v ≠ r` to `par v`. -/
private def parentGraph (r : V) (par : V → V) : SimpleGraph V :=
  SimpleGraph.fromRel fun v w => v ≠ r ∧ par v = w

private theorem parentGraph_adj {v w : V} :
    (parentGraph r par).Adj v w ↔ v ≠ w ∧ ((v ≠ r ∧ par v = w) ∨ (w ≠ r ∧ par w = v)) :=
  SimpleGraph.fromRel_adj _ _ _

variable (hd : ∀ v, v ≠ r → d (par v) + 1 = d v)
include hd

private theorem depth_le_of_walk {v w : V} (p : (parentGraph r par).Walk v w) :
    d w ≤ d v + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [SimpleGraph.Walk.length_cons]
    rcases (parentGraph_adj.mp h).2 with ⟨h₁, rfl⟩ | ⟨h₁, rfl⟩
    · have := hd _ h₁
      omega
    · have := hd _ h₁
      omega

private theorem reachable_parentGraph (v : V) : (parentGraph r par).Reachable r v := by
  induction hv : d v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    by_cases h : v = r
    · exact h ▸ SimpleGraph.Reachable.refl _
    · have hp := hd v h
      refine (ih (d (par v)) (by omega) (par v) rfl).trans (SimpleGraph.Adj.reachable ?_)
      refine parentGraph_adj.mpr ⟨fun he => ?_, Or.inr ⟨h, rfl⟩⟩
      rw [he] at hp
      omega

private theorem connected_parentGraph : (parentGraph r par).Connected :=
  have : Nonempty V := ⟨r⟩
  SimpleGraph.Connected.mk fun v w =>
    (reachable_parentGraph hd v).symm.trans (reachable_parentGraph hd w)

private theorem dist_parentGraph (hr : d r = 0) (v : V) : (parentGraph r par).dist r v = d v := by
  obtain ⟨p, hp⟩ := (reachable_parentGraph hd v).exists_walk_length_eq_dist
  have h₁ := depth_le_of_walk hd p
  refine le_antisymm ?_ (by omega)
  induction hv : d v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    by_cases h : v = r
    · subst h
      simp
    · have hp' := hd v h
      obtain ⟨q, hq⟩ := (reachable_parentGraph hd (par v)).exists_walk_length_eq_dist
      have hadj : (parentGraph r par).Adj (par v) v := by
        refine parentGraph_adj.mpr ⟨fun he => ?_, Or.inr ⟨h, rfl⟩⟩
        rw [he] at hp'
        omega
      have := (connected_parentGraph hd).dist_triangle (u := r) (v := par v) (w := v)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at this
      have := ih (d (par v)) (by omega) (par v) q hq (depth_le_of_walk hd q) rfl
      omega

private theorem isTree_parentGraph [Finite V] : (parentGraph r par).IsTree := by
  classical
  have := Fintype.ofFinite V
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨connected_parentGraph hd, ?_⟩
  have hadj : ∀ v : {v // v ≠ r}, (parentGraph r par).Adj v.1 (par v.1) := fun v =>
    parentGraph_adj.mpr ⟨fun he => by have := hd _ v.2; rw [← he] at this; omega,
      Or.inl ⟨v.2, rfl⟩⟩
  let e : {v // v ≠ r} → (parentGraph r par).edgeSet := fun v =>
    ⟨s(v.1, par v.1), (parentGraph r par).mem_edgeSet.mpr (hadj v)⟩
  have he : Function.Bijective e := by
    refine ⟨fun v w h => ?_, fun x => ?_⟩
    · rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h₁, -⟩ | ⟨h₁, h₂⟩
      · exact Subtype.ext h₁
      · have h₃ := hd _ v.2
        have h₄ := hd _ w.2
        rw [h₂] at h₃
        rw [← h₁] at h₄
        omega
    · obtain ⟨x, hx⟩ := x
      induction x using Sym2.ind with
      | _ a b =>
        rcases (parentGraph_adj.mp ((parentGraph r par).mem_edgeSet.mp hx)).2 with
          ⟨h₁, rfl⟩ | ⟨h₁, rfl⟩
        · exact ⟨⟨a, h₁⟩, rfl⟩
        · exact ⟨⟨b, h₁⟩, Subtype.ext Sym2.eq_swap⟩
  rw [← Nat.card_congr (Equiv.ofBijective e he), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  simp only [ne_eq]
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have := Fintype.card_pos_iff.mpr ⟨r⟩
  omega

end ParentGraph

private theorem mem_children_parentGraph {n : ℕ} {r : Fin n} {par : Fin n → Fin n} {d : Fin n → ℕ}
    (hd : ∀ v, v ≠ r → d (par v) + 1 = d v) (hr : d r = 0) (v w : Fin n) :
    w ∈ WantedExt.Biology.SackinIndexWanted.children (parentGraph r par) r v ↔
      w ≠ r ∧ par w = v := by
  classical
  simp only [WantedExt.Biology.SackinIndexWanted.children, Finset.mem_filter, Finset.mem_univ,
    true_and, dist_parentGraph hd hr, parentGraph_adj]
  constructor
  · rintro ⟨⟨-, ⟨h₁, rfl⟩ | h₁⟩, h₂⟩
    · have := hd _ h₁
      omega
    · exact h₁
  · rintro ⟨h₁, rfl⟩
    have := hd _ h₁
    exact ⟨⟨fun he => by rw [he] at this; omega, Or.inr ⟨h₁, rfl⟩⟩, by omega⟩

/-! ### The rooted tree of a planar binary tree -/

-- The rooted tree `toRootedTreeRep t` has the addresses `PlaneTree.nodes t` of the nodes of `t` as
-- vertices, each joined to the address one step shorter; its graph distance from the root is the
-- length of the address, so its Sackin index is the sum of the depths of the leaves of `t`.

section Addresses

variable {α : Type*}

private theorem dropLast_mem_nodes {t : PlaneTree α} {p : List Bool}
    (h : p ∈ nodes t) : p.dropLast ∈ nodes t :=
  PlaneTree.mem_nodes_of_prefix h (List.dropLast_prefix p)

private theorem append_mem_nodes (b : Bool) {t : PlaneTree α} {p : List Bool}
    (h : p ∈ nodes t) : p ++ [b] ∈ nodes t ↔ p ∉ leafNodes t :=
  ⟨fun h' => PlaneTree.notMem_leafNodes_of_mem_internalNodes
      (PlaneTree.mem_internalNodes_of_append_cons_mem_nodes h'),
    fun h' => PlaneTree.append_singleton_mem_nodes
      ((PlaneTree.mem_nodes_iff_or.mp h).resolve_right h') b⟩

/-- The root of the rooted tree of a planar binary tree. -/
private noncomputable def addrRoot (t : PlaneTree α) : Fin (nodes t).card :=
  (nodes t).equivFin ⟨[], nil_mem_nodes t⟩

/-- The parent of a vertex other than the root. -/
private noncomputable def addrParent (t : PlaneTree α) (v : Fin (nodes t).card) :
    Fin (nodes t).card :=
  (nodes t).equivFin ⟨((nodes t).equivFin.symm v).1.dropLast,
    dropLast_mem_nodes ((nodes t).equivFin.symm v).2⟩

private theorem addr_ne_root {t : PlaneTree α} {v : Fin (nodes t).card} :
    v ≠ addrRoot t ↔ ((nodes t).equivFin.symm v).1 ≠ [] := by
  rw [addrRoot, Ne, Ne, ← Equiv.symm_apply_eq, Subtype.ext_iff]

private theorem addrDepth_parent (t : PlaneTree α) (v : Fin (nodes t).card) (hv : v ≠ addrRoot t) :
    ((nodes t).equivFin.symm (addrParent t v)).1.length + 1 =
      ((nodes t).equivFin.symm v).1.length := by
  have := List.length_pos_iff.mpr (addr_ne_root.mp hv)
  simp only [addrParent, Equiv.symm_apply_apply, List.length_dropLast]
  omega

private theorem addrDepth_root (t : PlaneTree α) :
    ((nodes t).equivFin.symm (addrRoot t)).1.length = 0 := by
  simp [addrRoot]

private theorem card_children_addr (t : PlaneTree α) (v : Fin (nodes t).card) :
    (WantedExt.Biology.SackinIndexWanted.children (parentGraph (addrRoot t) (addrParent t))
      (addrRoot t) v).card =
      if ((nodes t).equivFin.symm v).1 ∈ leafNodes t then 0 else 2 := by
  classical
  obtain ⟨p, hp⟩ : ∃ p, p = ((nodes t).equivFin.symm v).1 := ⟨_, rfl⟩
  rw [← hp]
  have hmem := mem_children_parentGraph (d := fun w => ((nodes t).equivFin.symm w).1.length)
    (addrDepth_parent t) (addrDepth_root t) v
  have key : (WantedExt.Biology.SackinIndexWanted.children (parentGraph (addrRoot t)
      (addrParent t)) (addrRoot t) v).card =
      (({p ++ [false], p ++ [true]} : Finset (List Bool)).filter (· ∈ nodes t)).card := by
    refine Finset.card_bij' (fun w _ => ((nodes t).equivFin.symm w).1)
      (fun q hq => (nodes t).equivFin ⟨q, (Finset.mem_filter.mp hq).2⟩) ?_ ?_ ?_ ?_
    · intro w hw
      obtain ⟨h₁, h₂⟩ := (hmem w).mp hw
      have h₃ : (((nodes t).equivFin.symm w).1).dropLast = p := by
        rw [hp, ← h₂, addrParent, Equiv.symm_apply_apply]
      have h₄ := List.dropLast_append_getLast (addr_ne_root.mp h₁)
      rw [h₃] at h₄
      refine Finset.mem_filter.mpr ⟨?_, ((nodes t).equivFin.symm w).2⟩
      rw [← h₄]
      cases (((nodes t).equivFin.symm w).1).getLast (addr_ne_root.mp h₁) <;> simp
    · intro q hq
      obtain ⟨hq₁, hq₂⟩ := Finset.mem_filter.mp hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq₁
      rw [hmem, addr_ne_root, Equiv.symm_apply_apply]
      refine ⟨by rcases hq₁ with rfl | rfl <;> simp, ?_⟩
      rw [addrParent, ← Equiv.eq_symm_apply, Subtype.ext_iff]
      simp only [Equiv.symm_apply_apply]
      rw [← hp]
      rcases hq₁ with rfl | rfl <;> simp
    · intro w _
      simp
    · intro q _
      simp
  rw [key]
  have hp' : p ∈ nodes t := hp ▸ ((nodes t).equivFin.symm v).2
  have hne : p ++ [false] ≠ p ++ [true] := by simp
  split_ifs with h
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact fun h' => (append_mem_nodes false hp').mp h' h
    · exact fun h' => (append_mem_nodes true hp').mp h' h
  · rw [Finset.filter_true_of_mem, Finset.card_pair hne]
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact (append_mem_nodes false hp').mpr h
    · exact (append_mem_nodes true hp').mpr h

end Addresses

/-- **The rooted tree of a planar binary tree.** For a planar rooted binary tree $t$ with $m$
vertices, the rooted tree whose vertices are those of $t$, numbered $0, \dots, m - 1$ in some
order, whose edges join each vertex other than the root to its parent in $t$, and whose root is the
root of $t$.

Source: introduced here. -/
noncomputable def toRootedTreeRep {α : Type*} (t : PlaneTree α) :
    WantedExt.Biology.SackinIndexWanted.RootedTreeRep where
  vertexCount := (nodes t).card
  graph := parentGraph (addrRoot t) (addrParent t)
  root := addrRoot t
  isTree := isTree_parentGraph (d := fun w => ((nodes t).equivFin.symm w).1.length)
    (addrDepth_parent t)
  noUnary v := by
    rw [card_children_addr]
    split_ifs <;> simp

/-- **Sackin index of a planar binary tree.** The Sackin index of the rooted tree
`toRootedTreeRep t` of a planar rooted binary tree $t$ is the sum of the depths of the leaves of
$t$, the lengths of their addresses.

Source: derived here. -/
theorem sackinIndex_toRootedTreeRep {α : Type*} (t : PlaneTree α) :
    (WantedExt.Biology.SackinIndexWanted.sackinIndex).1
      (Quotient.mk WantedExt.Biology.SackinIndexWanted.rootedTreeSetoid (toRootedTreeRep t)) =
      ∑ p ∈ leafNodes t, p.length := by
  classical
  rw [WantedExt.Biology.SackinIndexWanted.sackinIndex.2]
  have hmem : ∀ x : Fin (toRootedTreeRep t).vertexCount,
      x ∈ WantedExt.Biology.SackinIndexWanted.leaves (toRootedTreeRep t) ↔
        ((nodes t).equivFin.symm x).1 ∈ leafNodes t := fun x => by
    have hch : (WantedExt.Biology.SackinIndexWanted.children (toRootedTreeRep t).graph
        (toRootedTreeRep t).root x).card =
        if ((nodes t).equivFin.symm x).1 ∈ leafNodes t then 0 else 2 := card_children_addr t x
    rw [WantedExt.Biology.SackinIndexWanted.leaves, Finset.mem_filter, ← Finset.card_eq_zero, hch]
    split_ifs with h <;> simp [h]
  refine Finset.sum_bij (fun x _ => ((nodes t).equivFin.symm x).1) (fun x hx => (hmem x).mp hx)
    (fun x _ y _ h => (nodes t).equivFin.symm.injective (Subtype.ext h)) (fun q hq => ?_)
    (fun x _ => dist_parentGraph (d := fun w => ((nodes t).equivFin.symm w).1.length)
      (addrDepth_parent t) (addrDepth_root t) x)
  exact ⟨(nodes t).equivFin ⟨q, PlaneTree.mem_nodes_of_mem_leafNodes hq⟩,
    (hmem _).mpr (by simpa using hq), by simp⟩

/-! ### The number of persistent characters -/

/-- **Number of persistent characters via the Sackin index** (Wicke and Fischer). Let $T$ be a
rooted binary phylogenetic tree on the taxa $X = \{0, \dots, n - 1\}$, given by a planar drawing
whose leaves carry each taxon exactly once, with a root edge from an extra vertex in state $0$.
A persistent extension of a binary character $f : X \to \{0, 1\}$ is an assignment of states to
the vertices of $T$ that agrees with $f$ at the leaves and has at most one edge from state $0$ to
state $1$ and at most one edge from state $1$ to state $0$, the root edge included; $f$ is
persistent on $T$ when it has one. Write $\mathcal P(T)$ for the number of persistent characters,
$l(f, T)$ for the count of Fitch's algorithm for $f$ on $T$, the parsimony score of $f$ with the
root edge ignored, $\mathcal P_2(T)$ for the number of persistent characters $f$ with
$l(f, T) = 2$, and $\mathcal S(T)$ for the Sackin index of $T$, the sum of the depths of its
leaves. The union nodes of $f$ on $T$ (`fitchUnionNodes`) are the vertices where the first phase
of Fitch's algorithm takes a union, and the Fitch set of a vertex (`fitchSetAt`) is the set that
this phase gives it. Call $T$ a caterpillar when every vertex of $T$ that is not a leaf has a leaf
among its two children. Then:

1. if $l(f, T) > 2$, then $f$ is not persistent; if $l(f, T) \le 1$, then $f$ is persistent; if
   $l(f, T) = 2$ and $u \ne w$ are the two union nodes of $f$ on $T$, then $f$ is persistent
   exactly when, after exchanging $u$ and $w$ if needed, $u$ is an ancestor of $w$ but not its
   parent and, with $v$ the child of $u$ on the path to $w$, every vertex at or below $v$ that is
   not at or below $w$ has the Fitch set $\{1\}$ and every vertex other than $u$ that is not at
   or below $v$ has the Fitch set $\{0\}$; and every persistent character has exactly one
   persistent extension with the fewest edges whose ends have different states, the root edge
   included;
2. $\mathcal P(T) = 2\,\mathcal S(T) - 2n + 4$; and, if $n \ge 2$, then
   $\mathcal P_2(T) = 2\,\mathcal S(T) - 6n + 8$;
3. for two such trees $T_1$ and $T_2$ on the same taxa, $\mathcal S(T_1) < \mathcal S(T_2)$ if and
   only if $\mathcal P(T_1) < \mathcal P(T_2)$; a caterpillar has the largest Sackin index among
   these trees, and a tree with the Sackin index of a caterpillar is a caterpillar; $T$ has
   $n^2 - n + 2$ persistent characters exactly when it is a caterpillar; and, with
   $k = \lceil \log_2 n \rceil$, $2nk - 2^{k+1} + 4 \le \mathcal P(T) \le n^2 - n + 2$.

Item 1 holds for every planar rooted binary tree whose leaves are labeled by elements of $X$, and
the formula for $\mathcal P(T)$, item 3 on caterpillars and the bounds hold for every $n \ge 1$.
The vertex $u$ is left out of the condition on the vertices that are not at or below $v$ because
the first phase gives it the set $\{0, 1\}$.

Source: [K. Wicke and M. Fischer, *Combinatorial views on persistent characters in phylogenetics*
(Section 2, pp. 3 and 6; Theorem 1 and Remark 1, p. 8; Proposition 1, p. 10; Theorem 2, p. 16;
Corollary 2, p. 20; Remark 3, p. 21; Proposition 2, p. 22)][wicke2020persistent], which states
items 1 and 2, the comparison of Sackin indices, that the caterpillar is the only tree with the
largest Sackin index and the only one with the most persistent characters, and the bounds for
rooted binary phylogenetic trees whose leaves carry each taxon exactly once, and states item 2 and
the bounds for $n \ge 2$; in its criterion for $l(f, T) = 2$ the condition on the vertices that
are not at or below $v$ includes $u$. The count $n^2 - n + 2$ for caterpillars is stated on the
ATLAS roadmap page *Number of persistent characters via the Sackin index*; item 1 for other leaf
labelings and the case $n = 1$ are derived here. -/
theorem persistentCount_sackinIndex :
    (∀ (t : PlaneTree (Fin N)) (f : Fin N → Bool),
      2 < (fitch f (unitTree (S := Bool) t)).2 → ¬ IsPersistent f t) ∧
    (∀ (t : PlaneTree (Fin N)) (f : Fin N → Bool),
      (fitch f (unitTree (S := Bool) t)).2 ≤ 1 → IsPersistent f t) ∧
    (∀ (t : PlaneTree (Fin N)) (f : Fin N → Bool) (u w : List Bool),
      (fitch f (unitTree (S := Bool) t)).2 = 2 → u ∈ fitchUnionNodes f t →
        w ∈ fitchUnionNodes f t → u ≠ w →
        (IsPersistent f t ↔ ∃ (u' w' : List Bool) (b : Bool),
          ((u' = u ∧ w' = w) ∨ (u' = w ∧ w' = u)) ∧ u' ++ [b] <+: w' ∧ u' ++ [b] ≠ w' ∧
          (∀ y ∈ t.nodes, u' ++ [b] <+: y → ¬ w' <+: y → fitchSetAt f t y = {true}) ∧
          (∀ y ∈ t.nodes, ¬ u' ++ [b] <+: y → y ≠ u' → fitchSetAt f t y = {false}))) ∧
    (∀ (t : PlaneTree (Fin N)) (f : Fin N → Bool), IsPersistent f t →
      let IsExtension : Bool × Labeling (unitTree (S := Bool) t) → Prop := fun e =>
        Agrees f (unitTree t) e.1 e.2 ∧
          (if e.1 then 1 else 0) + transitions false true (unitTree t) e.1 e.2 ≤ 1 ∧
          transitions true false (unitTree t) e.1 e.2 ≤ 1
      let changes : Bool × Labeling (unitTree (S := Bool) t) → ℕ := fun e =>
        (if e.1 then 1 else 0) + transitions false true (unitTree t) e.1 e.2 +
          transitions true false (unitTree t) e.1 e.2
      ∃! e, IsExtension e ∧ ∀ e', IsExtension e' → changes e ≤ changes e') ∧
    (∀ t : PlaneTree.On (Finset.univ : Finset (Fin N)), 2 ≤ N →
      (Nat.card {f : Fin N → Bool //
          IsPersistent f t.1 ∧ (fitch f (unitTree (S := Bool) t.1)).2 = 2} : ℤ) =
        2 * (WantedExt.Biology.SackinIndexWanted.sackinIndex.1
          (Quotient.mk _ (toRootedTreeRep t.1)) : ℤ) - 6 * N + 8) ∧
    (∀ t : PlaneTree.On (Finset.univ : Finset (Fin N)),
      (persistentCount t.1 : ℤ) =
        2 * (WantedExt.Biology.SackinIndexWanted.sackinIndex.1
          (Quotient.mk _ (toRootedTreeRep t.1)) : ℤ) - 2 * N + 4) ∧
    (∀ t₁ t₂ : PlaneTree.On (Finset.univ : Finset (Fin N)),
      WantedExt.Biology.SackinIndexWanted.sackinIndex.1 (Quotient.mk _ (toRootedTreeRep t₁.1)) <
          WantedExt.Biology.SackinIndexWanted.sackinIndex.1 (Quotient.mk _ (toRootedTreeRep t₂.1))
        ↔ persistentCount t₁.1 < persistentCount t₂.1) ∧
    (∀ t c : PlaneTree.On (Finset.univ : Finset (Fin N)),
      Epidemiology.TransmissionTrees.IsCaterpillar c.1.shape →
        WantedExt.Biology.SackinIndexWanted.sackinIndex.1 (Quotient.mk _ (toRootedTreeRep t.1)) ≤
            WantedExt.Biology.SackinIndexWanted.sackinIndex.1
              (Quotient.mk _ (toRootedTreeRep c.1)) ∧
          (WantedExt.Biology.SackinIndexWanted.sackinIndex.1
              (Quotient.mk _ (toRootedTreeRep t.1)) =
            WantedExt.Biology.SackinIndexWanted.sackinIndex.1
              (Quotient.mk _ (toRootedTreeRep c.1)) →
            Epidemiology.TransmissionTrees.IsCaterpillar t.1.shape)) ∧
    (∀ t : PlaneTree.On (Finset.univ : Finset (Fin N)),
      Epidemiology.TransmissionTrees.IsCaterpillar t.1.shape ↔
        persistentCount t.1 = N ^ 2 - N + 2) ∧
    (∀ t : PlaneTree.On (Finset.univ : Finset (Fin N)),
      2 * (N : ℤ) * Nat.clog 2 N - 2 ^ (Nat.clog 2 N + 1) + 4 ≤ persistentCount t.1 ∧
        persistentCount t.1 ≤ N ^ 2 - N + 2) := by
  have hN : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
  have hcat : ∀ t : PlaneTree.On (Finset.univ : Finset (Fin N)),
      Epidemiology.TransmissionTrees.IsCaterpillar t.1.shape ↔
        persistentCount t.1 = N ^ 2 - N + 2 := fun t => by
    rw [isCaterpillar_iff_persistentCount]
    omega
  refine ⟨fun t f h hp => absurd (fitch_le_two_of_isPersistent hp) (by omega),
    fun t f h => isPersistent_of_fitch_le_one h,
    fun t f u w h2 hu hw huw => isPersistent_iff_of_fitch_eq_two t f u w h2 hu hw huw,
    fun t f hf => existsUnique_minimal_extension t f hf, fun t hN => ?_, fun t => ?_,
    fun t₁ t₂ => ?_, fun t c hc => ?_, hcat,
    fun t => ⟨le_persistentCount t _, by have := persistentCount_add_le t; omega⟩⟩
  · rw [sackinIndex_toRootedTreeRep]
    have := persistentCount_add_two_mul t
    have := card_persistent_score_two t hN
    omega
  · rw [sackinIndex_toRootedTreeRep]
    have := persistentCount_add_two_mul t
    omega
  · rw [sackinIndex_toRootedTreeRep, sackinIndex_toRootedTreeRep]
    have := persistentCount_add_two_mul t₁
    have := persistentCount_add_two_mul t₂
    omega
  · rw [sackinIndex_toRootedTreeRep, sackinIndex_toRootedTreeRep]
    have h₁ := persistentCount_add_two_mul t
    have h₂ := persistentCount_add_two_mul c
    have h₃ := (hcat c).1 hc
    have h₄ := persistentCount_add_le t
    exact ⟨by omega, fun h => (hcat t).2 (by omega)⟩

end Domains.Biology.Phylogenetics.PersistentCharacters
