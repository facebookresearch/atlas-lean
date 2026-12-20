/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.DepthFirstSearchParenthesis
public import CSLibExt.Computability.Automata.NA.BuchiKosarajuEmptiness

import CSLibExt.Algorithms.Lean.Graph.StronglyConnectedComponents.Transpose

/-!
# Correctness of Kosaraju's strongly connected components algorithm

Kosaraju's algorithm (`Cslib.BuchiKosarajuEmptiness.kosarajuSCCs`) computes the decreasing
finish order `π` of the depth-first search of a directed graph `G` whose roots are the vertices
in the vertex order of `G` (`decreasingFinishAll`), runs the depth-first search of the transpose
`Gᵀ` (`DirectedAdjacency.transpose`) whose roots are the vertices in the order `π`, and splits the
discovery order of that search before each vertex it discovers without a parent, so that each
block is one tree of its depth-first forest.

## Main result

* `kosarajuSCCs_correct`: for a directed adjacency graph on a vertex type with decidable equality,
  a hash function and a Boolean equality test that agrees with equality, the blocks returned by
  Kosaraju's algorithm form an SCC partition of the graph (`IsSCCPartition`), their condensation
  is acyclic (`CondensationAcyclic`), and they are listed in a topological order of the
  condensation: an edge of the graph from a vertex of the `i`-th block to a vertex of the `j`-th
  block forces `i ≤ j`.

## Proof

The first search gives a form of the finishing-time lemma (T. H. Cormen, C. E. Leiserson,
R. L. Rivest and C. Stein, *Introduction to Algorithms*, 3rd ed. (2009), Lemma 22.14): if `v` is
reachable from `u`, some vertex strongly connected to `u` finishes no earlier than `v`
(`KosarajuInternal.exists_postorder_idxOf_le_of_reachable`). It follows from the interval nesting
of depth-first search (`dfsAll_treeAncestor_iff`) and its numbering properties
(`IsDFSNumbering`). In the second search, a root that precedes a forest root in the root list is
discovered before it (`KosarajuInternal.preorder_idxOf_lt_of_root_idxOf_lt`, an invariant of the
search machine). Together they show that the forest roots of the second search are the vertices
that come first in `π` within their strongly connected components, and that the tree of each is
its component (`KosarajuInternal.mem_block_iff_stronglyConnected`). An edge of `Gᵀ` leads to a
descendant or to a vertex discovered earlier, so an edge of `G` never leads to an earlier block.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib.Algorithms.Lean.StronglyConnectedComponents

open DepthFirstSearch DepthFirstSearch.Internal StronglyConnectedLowlink
open Cslib.BuchiKosarajuEmptiness

namespace KosarajuInternal

variable {V : Type u} [BEq V] [Hashable V] [LawfulBEq V]

/- The work stack holds the frames pushed for discovered vertices above the frames of the roots
not yet taken, in order, and every root already taken is visited. -/
def RootsTaken (roots : List V) (s : Machine V) : Prop :=
  ∃ k top, s.work = top ++ enterFrames none (roots.drop k) ∧
    (∀ r, Frame.enter none r ∉ top) ∧ ∀ x ∈ roots.take k, x ∈ s.visited

theorem rootsTaken_initial (roots : List V) : RootsTaken roots (initial roots) :=
  ⟨0, [], by simp [initial], by simp, by simp⟩

omit [BEq V] [Hashable V] [LawfulBEq V] in
theorem enterFrames_none_eq_cons {l : List V} {parent : Option V} {v : V}
    {work : List (Frame V)} (h : enterFrames none l = Frame.enter parent v :: work) :
    parent = none ∧ ∃ rest, l = v :: rest ∧ work = enterFrames none rest := by
  cases l with
  | nil => simp [enterFrames] at h
  | cons r rest =>
      simp only [enterFrames, List.map_cons, List.cons.injEq, Frame.enter.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨rfl, rest, rfl, rfl⟩

omit [BEq V] [Hashable V] [LawfulBEq V] in
theorem drop_eq_cons {roots rest : List V} {k : ℕ} {v : V} (h : roots.drop k = v :: rest) :
    roots[k]? = some v ∧ roots.drop (k + 1) = rest ∧ roots.take (k + 1) = roots.take k ++ [v] := by
  have hget : roots[k]? = some v := by
    rw [← List.head?_drop, h]
    rfl
  refine ⟨hget, ?_, ?_⟩
  · rw [List.drop_add_one_eq_tail_drop, h]
    rfl
  · rw [List.take_add_one, hget]
    rfl

omit [BEq V] [Hashable V] [LawfulBEq V] in
theorem enterFrames_some_ne (v r : V) (xs : List V) :
    Frame.enter none r ∉ enterFrames (some v) xs := by
  simp [enterFrames]

theorem rootsTaken_step (adj : DirectedAdjacency V) (roots : List V) {a b : Machine V}
    (hab : Step adj roots a b) (h : RootsTaken roots a) : RootsTaken roots b := by
  obtain ⟨k, top, hwork, htop, htaken⟩ := h
  cases hab with
  | skip parent v work hw hv =>
      cases top with
      | nil =>
          rw [hw, List.nil_append] at hwork
          obtain ⟨rfl, rest, hdrop, rfl⟩ := enterFrames_none_eq_cons hwork.symm
          obtain ⟨_, hdrop', htake⟩ := drop_eq_cons hdrop
          refine ⟨k + 1, [], by simp [hdrop'], by simp, ?_⟩
          intro x hx
          rw [htake, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact htaken x hx
          · exact hv
      | cons f top' =>
          rw [hw, List.cons_append, List.cons.injEq] at hwork
          obtain ⟨rfl, rfl⟩ := hwork
          exact ⟨k, top', rfl, fun r hr => htop r (List.mem_cons_of_mem _ hr), htaken⟩
  | discover parent v work hw hv =>
      cases top with
      | nil =>
          rw [hw, List.nil_append] at hwork
          obtain ⟨rfl, rest, hdrop, rfl⟩ := enterFrames_none_eq_cons hwork.symm
          obtain ⟨_, hdrop', htake⟩ := drop_eq_cons hdrop
          refine ⟨k + 1, enterFrames (some v) (adj.adjacency v) ++ [Frame.exit v],
            by simp [hdrop'], ?_, ?_⟩
          · intro r hr
            rw [List.mem_append, List.mem_singleton] at hr
            rcases hr with hr | hr
            · exact enterFrames_some_ne v r _ hr
            · cases hr
          · intro x hx
            rw [htake, List.mem_append, List.mem_singleton] at hx
            change x ∈ a.visited.insert v
            rcases hx with hx | rfl
            · exact Std.HashSet.mem_insert.mpr (Or.inr (htaken x hx))
            · exact Std.HashSet.mem_insert_self
      | cons f top' =>
          rw [hw, List.cons_append, List.cons.injEq] at hwork
          obtain ⟨rfl, rfl⟩ := hwork
          refine ⟨k, enterFrames (some v) (adj.adjacency v) ++ Frame.exit v :: top',
            by simp, ?_, ?_⟩
          · intro r hr
            rw [List.mem_append, List.mem_cons] at hr
            rcases hr with hr | hr | hr
            · exact enterFrames_some_ne v r _ hr
            · cases hr
            · exact htop r (List.mem_cons_of_mem _ hr)
          · intro x hx
            change x ∈ a.visited.insert v
            exact Std.HashSet.mem_insert.mpr (Or.inr (htaken x hx))
  | exit v work hw =>
      cases top with
      | nil =>
          rw [hw, List.nil_append] at hwork
          cases hdrop : roots.drop k with
          | nil => simp [hdrop, enterFrames] at hwork
          | cons r rest => simp [hdrop, enterFrames] at hwork
      | cons f top' =>
          rw [hw, List.cons_append, List.cons.injEq] at hwork
          obtain ⟨rfl, rfl⟩ := hwork
          exact ⟨k, top', rfl, fun r hr => htop r (List.mem_cons_of_mem _ hr), htaken⟩

/- When a root frame is on top of the work stack, it is the frame of the next root not yet taken,
and every root before it in the root list is visited. -/
theorem visited_of_root_on_top {roots : List V} {s : Machine V} (h : RootsTaken roots s)
    {v : V} {work : List (Frame V)} (hw : s.work = Frame.enter none v :: work) :
    ∀ x ∈ roots, roots.idxOf x < roots.idxOf v → x ∈ s.visited := by
  obtain ⟨k, top, hwork, htop, htaken⟩ := h
  cases top with
  | cons f top' =>
      rw [hw, List.cons_append, List.cons.injEq] at hwork
      exact absurd (hwork.1 ▸ List.mem_cons_self) (htop v)
  | nil =>
      rw [hw, List.nil_append] at hwork
      obtain ⟨_, rest, hdrop, _⟩ := enterFrames_none_eq_cons hwork.symm
      obtain ⟨hget, _, _⟩ := drop_eq_cons hdrop
      have hk : k < roots.length := (List.getElem?_eq_some_iff.mp hget).1
      have hvk : roots[k] = v := (List.getElem?_eq_some_iff.mp hget).2
      have hidx : roots.idxOf v ≤ k := by
        by_contra hlt
        have hfalse := List.not_of_lt_findIdx (p := fun y => y == v) (xs := roots)
          (i := k) (by simpa [List.idxOf] using (Nat.lt_of_not_le hlt))
        simp [hvk] at hfalse
      intro x hx hlt
      exact htaken x ((List.mem_take_iff_idxOf_lt hx).mpr (by omega))

/- A vertex discovered without a parent comes after every root that precedes it in the root
list: the preorder (reversed) lists each such root after it. -/
def RootOrder (roots : List V) (s : Machine V) : Prop :=
  ∀ ρ ∈ s.preorderRev, (∀ p, (ρ, p) ∉ s.parentsRev) →
    ∀ x ∈ roots, roots.idxOf x < roots.idxOf ρ → ∃ a b, s.preorderRev = a ++ ρ :: b ∧ x ∈ b

theorem rootOrder_initial (roots : List V) : RootOrder roots (initial roots) := by
  intro ρ hρ
  simp [initial] at hρ

theorem rootOrder_step (adj : DirectedAdjacency V) (roots : List V) {a b : Machine V}
    (hab : Step adj roots a b) (hinv : NumberingInternal.Inv adj a)
    (htaken : RootsTaken roots a) (h : RootOrder roots a) : RootOrder roots b := by
  cases hab with
  | skip parent v work hw hv => exact h
  | exit v work hw => exact h
  | discover parent v work hw hv =>
      intro ρ hρ hnopar x hx hlt
      change ρ ∈ v :: a.preorderRev at hρ
      change ∃ l r, v :: a.preorderRev = l ++ ρ :: r ∧ x ∈ r
      have hold : ∀ p, (ρ, p) ∉ a.parentsRev := by
        intro p hp
        cases parent with
        | none => exact hnopar p hp
        | some u => exact hnopar p (List.mem_cons_of_mem _ hp)
      rcases List.mem_cons.mp hρ with rfl | hρ
      · cases parent with
        | some u => exact absurd List.mem_cons_self (hnopar u)
        | none =>
            have hxv := visited_of_root_on_top htaken hw x hx hlt
            exact ⟨[], a.preorderRev, rfl, (hinv.vis x).1 hxv⟩
      · obtain ⟨l, r, heq, hxr⟩ := h ρ hρ hold x hx hlt
        exact ⟨v :: l, r, by rw [heq]; rfl, hxr⟩

theorem invariants_steps (adj : DirectedAdjacency V) (roots : List V) {s : Machine V}
    (h : Steps adj roots (initial roots) s) :
    NumberingInternal.Inv adj s ∧ RootsTaken roots s ∧ RootOrder roots s := by
  induction h with
  | refl =>
      exact ⟨NumberingInternal.inv_initial adj roots, rootsTaken_initial roots,
        rootOrder_initial roots⟩
  | tail _ hstep ih =>
      exact ⟨NumberingInternal.inv_step adj roots hstep ih.1,
        rootsTaken_step adj roots hstep ih.2.1,
        rootOrder_step adj roots hstep ih.1 ih.2.1 ih.2.2⟩

/- In a depth-first search from a list of roots, a root that precedes a forest root in the root
list is discovered before it. -/
theorem preorder_idxOf_lt_of_root_idxOf_lt (adj : DirectedAdjacency V) (roots : List V)
    {ρ x : V} (hρ : ρ ∈ (dfs adj roots).forestRoots) (hx : x ∈ roots)
    (hlt : roots.idxOf x < roots.idxOf ρ) :
    (dfs adj roots).preorder.idxOf x < (dfs adj roots).preorder.idxOf ρ := by
  have hρpre : ρ ∈ (dfs adj roots).preorder := by
    simp only [Traversal.forestRoots] at hρ
    exact List.mem_of_mem_filter hρ
  have hnopar : ∀ p, (ρ, p) ∉ (dfs adj roots).parents :=
    fun p => forestRoot_has_no_parent adj roots ρ p hρ
  have hnodup := preorder_nodup adj roots
  obtain ⟨final, hsteps, _, hfin⟩ := dfs_is_left_first adj roots
  obtain ⟨_, _, horder⟩ := invariants_steps adj roots hsteps
  rw [← hfin] at hρpre hnopar hnodup ⊢
  simp only [finish, List.mem_reverse] at hρpre hnopar hnodup ⊢
  obtain ⟨l, r, heq, hxr⟩ := horder ρ hρpre hnopar x hx hlt
  rw [heq] at hnodup ⊢
  apply idxOf_lt_of_before _ hnodup
  obtain ⟨c, d, hcd⟩ := List.append_of_mem (List.mem_reverse.mpr hxr)
  exact ⟨c, d, l.reverse, by simp [List.reverse_append, hcd]⟩

/-! ### Splitting a preorder at forest roots -/

/- A block of the split: a root followed by vertices that are no roots. -/
def BlockShape (S : Std.HashSet V) (B : List V) : Prop :=
  ∃ r rest, B = r :: rest ∧ S.contains r = true ∧ ∀ x ∈ rest, S.contains x = false

omit [LawfulBEq V] in
theorem splitPreorder_go_flatten (S : Std.HashSet V) (xs cur : List V) :
    (splitPreorder.go S xs cur).flatten = cur.reverse ++ xs := by
  induction xs generalizing cur with
  | nil => cases cur <;> simp [splitPreorder.go]
  | cons v rest ih =>
      by_cases hc : (S.contains v && !cur.isEmpty) = true
      · rw [splitPreorder.go, ite_eq_left hc, List.flatten_cons, ih]
        simp
      · rw [splitPreorder.go, ite_eq_right hc, ih]
        simp

omit [LawfulBEq V] in
theorem splitPreorder_go_shape (S : Std.HashSet V) (xs cur : List V)
    (hcur : cur = [] ∨ BlockShape S cur.reverse)
    (hhead : cur = [] → ∀ v rest, xs = v :: rest → S.contains v = true) :
    ∀ B ∈ splitPreorder.go S xs cur, BlockShape S B := by
  induction xs generalizing cur with
  | nil =>
      intro B hB
      cases cur with
      | nil => simp [splitPreorder.go] at hB
      | cons c cs =>
          simp only [splitPreorder.go, List.isEmpty_cons, Bool.false_eq_true, ite_false,
            List.mem_singleton] at hB
          subst hB
          rcases hcur with h | h
          · cases h
          · exact h
  | cons v rest ih =>
      intro B hB
      by_cases hc : (S.contains v && !cur.isEmpty) = true
      · rw [splitPreorder.go, ite_eq_left hc] at hB
        rw [Bool.and_eq_true] at hc
        rcases List.mem_cons.mp hB with rfl | hB
        · rcases hcur with h | h
          · simp [h] at hc
          · exact h
        · exact ih [v] (Or.inr ⟨v, [], by simp, hc.1, by simp⟩) (by simp) B hB
      · rw [splitPreorder.go, ite_eq_right hc] at hB
        refine ih (v :: cur) (Or.inr ?_) (by simp) B hB
        rcases hcur with rfl | ⟨r, rs, hrs, hr, hrest⟩
        · exact ⟨v, [], by simp, hhead rfl v rest rfl, by simp⟩
        · refine ⟨r, rs ++ [v], by simp [hrs], hr, ?_⟩
          intro x hx
          rw [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hrest x hx
          · have hne : cur ≠ [] := by
              rintro rfl
              simp at hrs
            have hne' : (!cur.isEmpty) = true := by
              cases cur with
              | nil => exact absurd rfl hne
              | cons _ _ => rfl
            simpa [hne'] using hc

theorem splitPreorder_flatten (roots preorder : List V) :
    (splitPreorder roots preorder).flatten = preorder := by
  rw [splitPreorder, splitPreorder_go_flatten]
  simp

theorem splitPreorder_shape (roots preorder : List V)
    (hhead : ∀ v rest, preorder = v :: rest → v ∈ roots) :
    ∀ B ∈ splitPreorder roots preorder,
      ∃ r rest, B = r :: rest ∧ r ∈ roots ∧ ∀ x ∈ rest, x ∉ roots := by
  have hcontains : ∀ x, (Std.HashSet.ofList roots).contains x = true ↔ x ∈ roots := by
    intro x
    rw [Std.HashSet.contains_ofList]
    exact List.contains_iff_mem
  intro B hB
  obtain ⟨r, rest, hrest, hr, hnot⟩ := splitPreorder_go_shape (Std.HashSet.ofList roots)
    preorder [] (Or.inl rfl) (fun _ v rest h => (hcontains v).mpr (hhead v rest h)) B hB
  refine ⟨r, rest, hrest, (hcontains r).mp hr, fun x hx hmem => ?_⟩
  have := (hcontains x).mpr hmem
  rw [hnot x hx] at this
  cases this

/-! ### Lists and positions -/

omit [Hashable V] in
theorem idxOf_lt_of_mem_append {A C : List V} (hnd : (A ++ C).Nodup) {x y : V} (hx : x ∈ A)
    (hy : y ∈ C) : (A ++ C).idxOf x < (A ++ C).idxOf y := by
  have hyA : y ∉ A := fun h => List.disjoint_of_nodup_append hnd h hy
  rw [List.idxOf_append, List.idxOf_append, ite_eq_left hx, ite_eq_right hyA]
  have := List.idxOf_lt_length_of_mem hx
  omega

omit [Hashable V] in
theorem idxOf_reverse_add {l : List V} (hl : l.Nodup) {x : V} (hx : x ∈ l) :
    l.reverse.idxOf x + l.idxOf x + 1 = l.length := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
      rw [List.nodup_cons] at hl
      rw [List.reverse_cons, List.idxOf_append, List.length_cons]
      by_cases hxa : x = a
      · subst hxa
        have hnot : x ∉ l.reverse := by simpa using hl.1
        rw [ite_eq_right hnot, List.idxOf_cons_self, List.idxOf_cons_self]
        simp
      · have hxl : x ∈ l := by simpa [hxa] using hx
        rw [ite_eq_left (List.mem_reverse.mpr hxl), List.idxOf_cons_ne _ (Ne.symm hxa)]
        have := ih hl.2 hxl
        omega

omit [BEq V] [Hashable V] [LawfulBEq V] in
theorem exists_min_of {α : Type*} (num : α → ℕ) {P : α → Prop} {v : α} (hv : P v) :
    ∃ x, P x ∧ ∀ y, P y → num x ≤ num y := by
  classical
  have hex : ∃ k, ∃ x, P x ∧ num x = k := ⟨num v, v, hv, rfl⟩
  obtain ⟨x, hx, hxk⟩ := Nat.find_spec hex
  exact ⟨x, hx, fun y hy => hxk ▸ Nat.find_min' hex ⟨y, hy, rfl⟩⟩

omit [BEq V] [Hashable V] [LawfulBEq V] in
private theorem block_eq_of_common_member {blocks : List (List V)}
    (pairwise : blocks.Pairwise List.Disjoint) {left right : List V}
    (leftMem : left ∈ blocks) (rightMem : right ∈ blocks) {vertex : V}
    (vertexLeft : vertex ∈ left) (vertexRight : vertex ∈ right) : left = right := by
  induction blocks with
  | nil => simp at leftMem
  | cons head tail induction =>
      have pairwiseFacts := List.pairwise_cons.mp pairwise
      rcases List.mem_cons.mp leftMem with rfl | leftTail
      · rcases List.mem_cons.mp rightMem with rfl | rightTail
        · rfl
        · exact False.elim
            ((List.disjoint_left.mp (pairwiseFacts.1 right rightTail)) vertexLeft vertexRight)
      · rcases List.mem_cons.mp rightMem with rfl | rightTail
        · exact False.elim
            ((List.disjoint_left.mp (pairwiseFacts.1 left leftTail)) vertexRight vertexLeft)
        · exact induction pairwiseFacts.2 leftTail rightTail

/- In a list of blocks whose concatenation has no repeated vertex, a vertex of an earlier block
comes before a vertex of a later block in the concatenation. -/
omit [Hashable V] in
theorem idxOf_flatten_lt {blocks : List (List V)} (hnd : blocks.flatten.Nodup) {i j : ℕ}
    (hi : i < blocks.length) (hj : j < blocks.length) (hij : i < j) {x y : V}
    (hx : x ∈ blocks[i]) (hy : y ∈ blocks[j]) :
    blocks.flatten.idxOf x < blocks.flatten.idxOf y := by
  have hsplit : blocks.flatten = (blocks.take j).flatten ++ (blocks.drop j).flatten := by
    rw [← List.flatten_append, List.take_append_drop]
  have hxA : x ∈ (blocks.take j).flatten := by
    refine List.mem_flatten.mpr ⟨blocks[i], ?_, hx⟩
    rw [List.mem_take_iff_getElem]
    exact ⟨i, by omega, rfl⟩
  have hyC : y ∈ (blocks.drop j).flatten := by
    rw [List.drop_eq_getElem_cons hj, List.flatten_cons]
    exact List.mem_append_left _ hy
  rw [hsplit] at hnd ⊢
  exact idxOf_lt_of_mem_append hnd hxA hyC

/-! ### Forest roots -/

theorem mem_forestRoots_iff (adj : DirectedAdjacency V) (roots : List V) (v : V) :
    v ∈ (dfs adj roots).forestRoots ↔
      v ∈ (dfs adj roots).preorder ∧ ∀ p, (v, p) ∉ (dfs adj roots).parents := by
  constructor
  · intro hv
    have hpre : v ∈ (dfs adj roots).preorder := by
      simp only [Traversal.forestRoots] at hv
      exact List.mem_of_mem_filter hv
    exact ⟨hpre, fun p => forestRoot_has_no_parent adj roots v p hv⟩
  · rintro ⟨hpre, hnopar⟩
    rcases mem_forestRoots_or_existsUnique_parent adj roots v hpre with h | ⟨p, hp, _⟩
    · exact h
    · exact absurd hp (hnopar p)

theorem head_preorder_mem_forestRoots (adj : DirectedAdjacency V) (roots : List V) {v : V}
    {rest : List V} (h : (dfs adj roots).preorder = v :: rest) :
    v ∈ (dfs adj roots).forestRoots := by
  refine (mem_forestRoots_iff adj roots v).mpr ⟨h ▸ List.mem_cons_self, fun p hp => ?_⟩
  have hlt := idxOf_lt_of_before (parent_before_child adj roots v p hp) (preorder_nodup adj roots)
  rw [h, List.idxOf_cons_self] at hlt
  exact Nat.not_lt_zero _ hlt

theorem eq_of_treeAncestor_forestRoot {adj : DirectedAdjacency V} {roots : List V} {a r : V}
    (hr : r ∈ (dfs adj roots).forestRoots) (h : TreeAncestor (dfs adj roots).parents a r) :
    a = r := by
  rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨c, _, hrc⟩
  · rfl
  · exact absurd hrc (forestRoot_has_no_parent adj roots r c hr)

theorem exists_forestRoot_treeAncestor (adj : DirectedAdjacency V) (roots : List V) {v : V}
    (hv : v ∈ (dfs adj roots).preorder) :
    ∃ r ∈ (dfs adj roots).forestRoots, TreeAncestor (dfs adj roots).parents r v := by
  obtain ⟨r, hr, hchain⟩ := parent_chain_reaches_root adj roots v hv
  exact ⟨r, hr, Relation.reflTransGen_swap.mpr hchain⟩

/-! ### The first pass: finishing times of strongly connected components -/

section FirstPass

variable (graph : DirectedAdjacency V)

/- If `G` has an edge from `u` to `y`, every vertex strongly connected to `y` finishes in the
whole-graph search no later than some vertex strongly connected to `u` (a form of T. H. Cormen,
C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*, 3rd ed. (2009),
Lemma 22.14). -/
theorem exists_postorder_idxOf_le_of_edge {u y : V} (huy : graph.Edge u y) {v : V}
    (hyv : StronglyConnected graph y v) :
    ∃ w, StronglyConnected graph u w ∧
      (dfsAll graph).postorder.idxOf v ≤ (dfsAll graph).postorder.idxOf w := by
  have hnum := dfsAll_isDFSNumbering graph
  by_cases hyu : graph.Reachable y u
  · exact ⟨v, ⟨(Relation.ReflTransGen.single huy).trans hyv.1, hyv.2.trans hyu⟩, le_rfl⟩
  obtain ⟨x, hx, hxmin⟩ := exists_min_of (fun z => (dfsAll graph).preorder.idxOf z)
    (P := fun z => StronglyConnected graph u z ∨ StronglyConnected graph y z)
    (Or.inl (stronglyConnected_refl graph u))
  rcases hx with hux | hyx
  · have hfirst : IsFirstInComponent graph (fun z => (dfsAll graph).preorder.idxOf z) x :=
      fun w hxw => hxmin w (Or.inl (hux.trans hxw))
    have hxu : TreeAncestor (dfsAll graph).parents x u :=
      treeAncestor_of_first hnum hfirst hux.symm
    have hxy : TreeAncestor (dfsAll graph).parents x y := by
      rcases hnum.edge_cases u y huy with huy' | hlt
      · exact hxu.trans huy'
      · exact hnum.treeAncestor_of_between x u y hxu
          (hxmin y (Or.inr (stronglyConnected_refl graph y))) hlt.le
    obtain ⟨z, hz, hzmin⟩ := exists_min_of (fun z => (dfsAll graph).preorder.idxOf z)
      (P := fun z => StronglyConnected graph y z) (stronglyConnected_refl graph y)
    have hzfirst : IsFirstInComponent graph (fun z => (dfsAll graph).preorder.idxOf z) z :=
      fun w hzw => hzmin w (hz.trans hzw)
    have hzy : TreeAncestor (dfsAll graph).parents z y :=
      treeAncestor_of_first hnum hzfirst hz.symm
    have hzv : TreeAncestor (dfsAll graph).parents z v :=
      treeAncestor_of_first hnum hzfirst (hz.symm.trans hyv)
    have hxz : TreeAncestor (dfsAll graph).parents x z :=
      hnum.treeAncestor_of_between x y z hxy (hxmin z (Or.inr hz))
        (hnum.num_le_of_treeAncestor z y hzy)
    exact ⟨x, hux, ((dfsAll_treeAncestor_iff graph x v).mp (hxz.trans hzv)).2⟩
  · have hfirst : IsFirstInComponent graph (fun z => (dfsAll graph).preorder.idxOf z) x :=
      fun w hxw => hxmin w (Or.inr (hyx.trans hxw))
    have hxv : TreeAncestor (dfsAll graph).parents x v :=
      treeAncestor_of_first hnum hfirst (hyx.symm.trans hyv)
    have hnxu : ¬ TreeAncestor (dfsAll graph).parents x u :=
      fun h => hyu (hyx.1.trans (treeAncestor_edge_reachable hnum h))
    have hxu : (dfsAll graph).preorder.idxOf x ≤ (dfsAll graph).preorder.idxOf u :=
      hxmin u (Or.inl (stronglyConnected_refl graph u))
    have hlt : (dfsAll graph).postorder.idxOf x < (dfsAll graph).postorder.idxOf u := by
      by_contra hge
      exact hnxu ((dfsAll_treeAncestor_iff graph x u).mpr ⟨hxu, Nat.le_of_not_lt hge⟩)
    exact ⟨u, stronglyConnected_refl graph u,
      ((dfsAll_treeAncestor_iff graph x v).mp hxv).2.trans hlt.le⟩

/- If `v` is reachable from `u`, then `v` finishes in the whole-graph search no later than some
vertex strongly connected to `u`. -/
theorem exists_postorder_idxOf_le_of_reachable {u v : V} (huv : graph.Reachable u v) :
    ∃ w, StronglyConnected graph u w ∧
      (dfsAll graph).postorder.idxOf v ≤ (dfsAll graph).postorder.idxOf w := by
  induction huv using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨v, stronglyConnected_refl graph v, le_rfl⟩
  | head huy _ ih =>
      obtain ⟨w₁, hyw₁, hle₁⟩ := ih
      obtain ⟨w, huw, hle⟩ := exists_postorder_idxOf_le_of_edge graph huy hyw₁
      exact ⟨w, huw, hle₁.trans hle⟩

/- The same in decreasing finish order: if `v` is reachable from `u`, some vertex strongly
connected to `u` comes no later than `v` in the whole-graph decreasing finish order. -/
theorem exists_idxOf_le_of_reachable {u v : V} (huv : graph.Reachable u v) :
    ∃ w, StronglyConnected graph u w ∧
      (decreasingFinishAll graph).idxOf w ≤ (decreasingFinishAll graph).idxOf v := by
  obtain ⟨w, huw, hle⟩ := exists_postorder_idxOf_le_of_reachable graph huv
  refine ⟨w, huw, ?_⟩
  have hnd : (dfsAll graph).postorder.Nodup := postorder_nodup graph graph.vertices
  have h₁ := idxOf_reverse_add hnd (mem_dfsAll_postorder graph v)
  have h₂ := idxOf_reverse_add hnd (mem_dfsAll_postorder graph w)
  change (dfsAll graph).postorder.reverse.idxOf w ≤ (dfsAll graph).postorder.reverse.idxOf v
  omega

end FirstPass

/-! ### The second pass -/

section SecondPass

variable [DecidableEq V]

/- The transpose of a graph with its vertices listed in the whole-graph decreasing finish order of
the graph: the second pass of Kosaraju's algorithm is the whole-graph search of this graph. -/
def secondPass (graph : DirectedAdjacency V) : DirectedAdjacency V where
  vertices := decreasingFinishAll graph
  vertices_nodup := decreasingFinishAll_nodup graph
  vertices_complete := mem_decreasingFinishAll graph
  adjacency := graph.transpose.adjacency

theorem dfs_transpose_eq_dfsAll_secondPass (graph : DirectedAdjacency V) :
    dfs graph.transpose (decreasingFinishAll graph) = dfsAll (secondPass graph) := by
  have hsteps : ∀ {a b : Machine V}, Steps graph.transpose (decreasingFinishAll graph) a b →
      Steps (secondPass graph) (decreasingFinishAll graph) a b := by
    intro a b h
    induction h with
    | refl => exact .refl
    | tail _ hstep ih =>
        refine ih.tail ?_
        cases hstep with
        | skip parent v work hw hv => exact Step.skip _ parent v work hw hv
        | discover parent v work hw hv => exact Step.discover _ parent v work hw hv
        | exit v work hw => exact Step.exit _ v work hw
  obtain ⟨final, hs, hwork, hfin⟩ := dfs_is_left_first graph.transpose (decreasingFinishAll graph)
  exact IsLeftFirstDFS.eq_dfs ⟨final, hsteps hs, hwork, hfin⟩

variable {graph : DirectedAdjacency V}

theorem secondPass_edge {a b : V} : (secondPass graph).Edge a b ↔ graph.Edge b a :=
  DirectedAdjacency.edge_transpose

theorem secondPass_reachable {a b : V} :
    (secondPass graph).Reachable a b ↔ graph.Reachable b a :=
  DirectedAdjacency.reachable_transpose_iff

theorem secondPass_stronglyConnected {a b : V} :
    StronglyConnected (secondPass graph) a b ↔ StronglyConnected graph a b :=
  stronglyConnected_transpose_iff

variable (graph)

/- A vertex that comes first in the decreasing finish order among the vertices of its strongly
connected component is a root of the second pass's depth-first forest. -/
theorem mem_forestRoots_of_first {t : V}
    (ht : IsFirstInComponent graph (fun x => (decreasingFinishAll graph).idxOf x) t) :
    t ∈ (dfsAll (secondPass graph)).forestRoots := by
  obtain ⟨ρ, hρ, hanc⟩ := exists_forestRoot_treeAncestor (secondPass graph)
    (secondPass graph).vertices (mem_dfsAll_preorder (secondPass graph) t)
  by_cases hρt : ρ = t
  · exact hρt ▸ hρ
  exfalso
  have hreach : graph.Reachable t ρ :=
    secondPass_reachable.mp (treeAncestor_edge_reachable (dfsAll_isDFSNumbering _) hanc)
  obtain ⟨w, htw, hwρ⟩ := exists_idxOf_le_of_reachable graph hreach
  have htw' : (decreasingFinishAll graph).idxOf t ≤ (decreasingFinishAll graph).idxOf w :=
    ht w htw
  have hne : (decreasingFinishAll graph).idxOf t ≠ (decreasingFinishAll graph).idxOf ρ :=
    fun h => hρt ((List.idxOf_inj (mem_decreasingFinishAll graph t)).mp h).symm
  have hlt : (decreasingFinishAll graph).idxOf t < (decreasingFinishAll graph).idxOf ρ := by
    omega
  have h₁ := preorder_idxOf_lt_of_root_idxOf_lt (secondPass graph) (decreasingFinishAll graph)
    hρ (mem_decreasingFinishAll graph t) hlt
  have h₂ : (dfsAll (secondPass graph)).preorder.idxOf ρ ≤
      (dfsAll (secondPass graph)).preorder.idxOf t :=
    (dfsAll_isDFSNumbering (secondPass graph)).num_le_of_treeAncestor ρ t hanc
  change (dfsAll (secondPass graph)).preorder.idxOf t <
    (dfsAll (secondPass graph)).preorder.idxOf ρ at h₁
  omega

/- Such a vertex is also discovered first among the vertices of its component in the second
pass. -/
theorem isFirstInComponent_secondPass {t : V}
    (ht : IsFirstInComponent graph (fun x => (decreasingFinishAll graph).idxOf x) t) :
    IsFirstInComponent (secondPass graph)
      (fun x => (dfsAll (secondPass graph)).preorder.idxOf x) t := by
  obtain ⟨d, hd, hdmin⟩ := exists_min_of (fun x => (dfsAll (secondPass graph)).preorder.idxOf x)
    (P := fun z => StronglyConnected (secondPass graph) t z)
    (stronglyConnected_refl (secondPass graph) t)
  have hdfirst : IsFirstInComponent (secondPass graph)
      (fun x => (dfsAll (secondPass graph)).preorder.idxOf x) d :=
    fun w hdw => hdmin w (hd.trans hdw)
  have hdt : TreeAncestor (dfsAll (secondPass graph)).parents d t :=
    treeAncestor_of_first (dfsAll_isDFSNumbering _) hdfirst hd.symm
  obtain rfl := eq_of_treeAncestor_forestRoot (mem_forestRoots_of_first graph ht) hdt
  exact hdfirst

/- The tree of the second pass rooted at such a vertex is its strongly connected component. -/
theorem treeAncestor_iff_of_first {t : V}
    (ht : IsFirstInComponent graph (fun x => (decreasingFinishAll graph).idxOf x) t) (v : V) :
    TreeAncestor (dfsAll (secondPass graph)).parents t v ↔ StronglyConnected graph t v := by
  have hnum := dfsAll_isDFSNumbering (secondPass graph)
  constructor
  · intro htv
    obtain ⟨t', hvt', ht'min⟩ := exists_min_of (fun x => (decreasingFinishAll graph).idxOf x)
      (P := fun z => StronglyConnected graph v z) (stronglyConnected_refl graph v)
    have ht'first : IsFirstInComponent graph (fun x => (decreasingFinishAll graph).idxOf x) t' :=
      fun w h => ht'min w (hvt'.trans h)
    have ht'v : TreeAncestor (dfsAll (secondPass graph)).parents t' v :=
      treeAncestor_of_first hnum (isFirstInComponent_secondPass graph ht'first)
        (secondPass_stronglyConnected.mpr hvt'.symm)
    rcases le_total ((dfsAll (secondPass graph)).preorder.idxOf t)
        ((dfsAll (secondPass graph)).preorder.idxOf t') with hle | hle
    · have htt' := hnum.treeAncestor_of_between t v t' htv hle
        (hnum.num_le_of_treeAncestor t' v ht'v)
      obtain rfl := eq_of_treeAncestor_forestRoot (mem_forestRoots_of_first graph ht'first) htt'
      exact hvt'.symm
    · have ht't := hnum.treeAncestor_of_between t' v t ht'v hle
        (hnum.num_le_of_treeAncestor t v htv)
      obtain rfl := eq_of_treeAncestor_forestRoot (mem_forestRoots_of_first graph ht) ht't
      exact hvt'.symm
  · intro htv
    exact treeAncestor_of_first hnum (isFirstInComponent_secondPass graph ht)
      (secondPass_stronglyConnected.mpr htv)

/- Every root of the second pass's depth-first forest comes first in the decreasing finish order
among the vertices of its strongly connected component. -/
theorem first_of_mem_forestRoots {r : V} (hr : r ∈ (dfsAll (secondPass graph)).forestRoots) :
    IsFirstInComponent graph (fun x => (decreasingFinishAll graph).idxOf x) r := by
  obtain ⟨t, hrt, htmin⟩ := exists_min_of (fun x => (decreasingFinishAll graph).idxOf x)
    (P := fun z => StronglyConnected graph r z) (stronglyConnected_refl graph r)
  have htfirst : IsFirstInComponent graph (fun x => (decreasingFinishAll graph).idxOf x) t :=
    fun w h => htmin w (hrt.trans h)
  have htr := (treeAncestor_iff_of_first graph htfirst r).mpr hrt.symm
  obtain rfl := eq_of_treeAncestor_forestRoot hr htr
  exact htfirst

theorem kosarajuSCCs_eq :
    kosarajuSCCs graph = splitPreorder (dfsAll (secondPass graph)).forestRoots
      (dfsAll (secondPass graph)).preorder := by
  change splitPreorder (dfs graph.transpose (decreasingFinishAll graph)).forestRoots
    (dfs graph.transpose (decreasingFinishAll graph)).preorder = _
  rw [dfs_transpose_eq_dfsAll_secondPass]

theorem kosarajuSCCs_flatten :
    (kosarajuSCCs graph).flatten = (dfsAll (secondPass graph)).preorder := by
  rw [kosarajuSCCs_eq, splitPreorder_flatten]

theorem kosarajuSCCs_flatten_nodup : (kosarajuSCCs graph).flatten.Nodup := by
  rw [kosarajuSCCs_flatten]
  exact preorder_nodup _ _

theorem kosarajuSCCs_shape :
    ∀ B ∈ kosarajuSCCs graph, ∃ r rest, B = r :: rest ∧
      r ∈ (dfsAll (secondPass graph)).forestRoots ∧
      ∀ x ∈ rest, x ∉ (dfsAll (secondPass graph)).forestRoots := by
  rw [kosarajuSCCs_eq]
  exact splitPreorder_shape _ _ fun v rest h => head_preorder_mem_forestRoots _ _ h

/- Each block of the split is the tree of the second pass rooted at its first vertex. -/
theorem mem_block_iff_treeAncestor {r : V} {rest : List V}
    (hB : r :: rest ∈ kosarajuSCCs graph) (v : V) :
    v ∈ r :: rest ↔ TreeAncestor (dfsAll (secondPass graph)).parents r v := by
  have hnum := dfsAll_isDFSNumbering (secondPass graph)
  have hnd := kosarajuSCCs_flatten_nodup graph
  have hflat := kosarajuSCCs_flatten graph
  -- membership in a block gives the block's first vertex as an ancestor
  have forward : ∀ {r' : V} {rest' : List V}, r' :: rest' ∈ kosarajuSCCs graph →
      ∀ w ∈ r' :: rest', TreeAncestor (dfsAll (secondPass graph)).parents r' w := by
    intro r' rest' hB' w hw
    obtain ⟨r₀, rest₀, heq, hr', hnot⟩ := kosarajuSCCs_shape graph _ hB'
    rw [List.cons.injEq] at heq
    obtain ⟨hr₀, hrest₀⟩ := heq
    subst hr₀ hrest₀
    have hwpre : w ∈ (dfsAll (secondPass graph)).preorder :=
      hflat ▸ List.mem_flatten.mpr ⟨_, hB', hw⟩
    obtain ⟨ρ, hρ, hρw⟩ := exists_forestRoot_treeAncestor (secondPass graph)
      (secondPass graph).vertices hwpre
    change ρ ∈ (dfsAll (secondPass graph)).forestRoots at hρ
    change TreeAncestor (dfsAll (secondPass graph)).parents ρ w at hρw
    by_cases hρr : ρ = r'
    · exact hρr ▸ hρw
    exfalso
    obtain ⟨bs₁, bs₂, hsplit⟩ := List.append_of_mem hB'
    have hflat' : (dfsAll (secondPass graph)).preorder =
        bs₁.flatten ++ ((r' :: rest') ++ bs₂.flatten) := by
      rw [← hflat, hsplit, List.flatten_append, List.flatten_cons]
    have hnd' : (bs₁.flatten ++ ((r' :: rest') ++ bs₂.flatten)).Nodup := by
      rw [← hflat']
      exact preorder_nodup _ _
    have hρpre : ρ ∈ bs₁.flatten ++ ((r' :: rest') ++ bs₂.flatten) := by
      rw [← hflat']
      exact ((mem_forestRoots_iff _ _ ρ).mp hρ).1
    have hρle : (dfsAll (secondPass graph)).preorder.idxOf ρ ≤
        (dfsAll (secondPass graph)).preorder.idxOf w :=
      hnum.num_le_of_treeAncestor ρ w hρw
    rw [hflat'] at hρle
    rcases List.mem_append.mp hρpre with hρ₁ | hρ₂
    · -- `ρ` lies in an earlier block, so it is an ancestor of `r'`
      have hlt := idxOf_lt_of_mem_append hnd' hρ₁ (List.mem_append_left _ List.mem_cons_self)
      have hrw : (bs₁.flatten ++ ((r' :: rest') ++ bs₂.flatten)).idxOf r' ≤
          (bs₁.flatten ++ ((r' :: rest') ++ bs₂.flatten)).idxOf w := by
        rcases List.mem_cons.mp hw with rfl | hwrest
        · exact le_rfl
        · have hnd'' : ((bs₁.flatten ++ [r']) ++ (rest' ++ bs₂.flatten)).Nodup := by
            simpa [List.append_assoc] using hnd'
          have := idxOf_lt_of_mem_append hnd'' (List.mem_append_right _ List.mem_cons_self)
            (List.mem_append_left _ hwrest)
          simp only [List.append_assoc, List.singleton_append] at this
          exact this.le
      have hρr' : TreeAncestor (dfsAll (secondPass graph)).parents ρ r' := by
        refine hnum.treeAncestor_of_between ρ w r' hρw ?_ ?_
        · rw [hflat']
          exact hlt.le
        · rw [hflat']
          exact hrw
      exact hρr (eq_of_treeAncestor_forestRoot hr' hρr')
    · rcases List.mem_append.mp hρ₂ with hρB | hρ₃
      · rcases List.mem_cons.mp hρB with rfl | hρrest
        · exact hρr rfl
        · exact hnot ρ hρrest hρ
      · -- `ρ` lies in a later block, so it comes after `w`
        have hnd'' : ((bs₁.flatten ++ (r' :: rest')) ++ bs₂.flatten).Nodup := by
          simpa [List.append_assoc] using hnd'
        have := idxOf_lt_of_mem_append hnd'' (List.mem_append_right _ hw) hρ₃
        simp only [List.append_assoc] at this
        omega
  constructor
  · exact forward hB v
  · intro hrv
    have hvpre : v ∈ (kosarajuSCCs graph).flatten := by
      rw [hflat]
      exact mem_dfsAll_preorder _ v
    obtain ⟨B', hB', hvB'⟩ := List.mem_flatten.mp hvpre
    obtain ⟨r', rest', rfl, hr', _⟩ := kosarajuSCCs_shape graph B' hB'
    obtain ⟨_, _, heq, hr, _⟩ := kosarajuSCCs_shape graph _ hB
    obtain ⟨rfl, rfl⟩ := List.cons.inj heq
    have hr'v := forward hB' v hvB'
    have hrr' : r = r' := by
      rcases le_total ((dfsAll (secondPass graph)).preorder.idxOf r)
          ((dfsAll (secondPass graph)).preorder.idxOf r') with hle | hle
      · exact eq_of_treeAncestor_forestRoot hr'
          (hnum.treeAncestor_of_between r v r' hrv hle (hnum.num_le_of_treeAncestor r' v hr'v))
      · exact (eq_of_treeAncestor_forestRoot hr
          (hnum.treeAncestor_of_between r' v r hr'v hle
            (hnum.num_le_of_treeAncestor r v hrv))).symm
    subst hrr'
    have hpair := (List.nodup_flatten.mp hnd).2
    have hsame := block_eq_of_common_member hpair hB hB' List.mem_cons_self List.mem_cons_self
    exact hsame ▸ hvB'

/- Each block of `kosarajuSCCs` is the strongly connected component of its first vertex. -/
theorem mem_block_iff_stronglyConnected {r : V} {rest : List V}
    (hB : r :: rest ∈ kosarajuSCCs graph) (v : V) :
    v ∈ r :: rest ↔ StronglyConnected graph r v := by
  obtain ⟨_, _, heq, hr, _⟩ := kosarajuSCCs_shape graph _ hB
  obtain ⟨rfl, rfl⟩ := List.cons.inj heq
  rw [mem_block_iff_treeAncestor graph hB]
  exact treeAncestor_iff_of_first graph (first_of_mem_forestRoots graph hr) v

end SecondPass

omit [BEq V] [Hashable V] [LawfulBEq V] in
/- An SCC partition has an acyclic condensation. -/
theorem condensationAcyclic_of_isSCCPartition {graph : DirectedAdjacency V}
    {blocks : List (List V)} (h : IsSCCPartition graph blocks) :
    CondensationAcyclic graph blocks := by
  rintro S hS T hT ⟨s, hs, t, ht, hst⟩ ⟨t', ht', s', hs', hts⟩
  have htt' : StronglyConnected graph t t' := (h.maximal T hT t ht t').mpr ht'
  have hs's : StronglyConnected graph s' s := (h.maximal S hS s' hs' s).mpr hs
  have htS : t ∈ S := (h.maximal S hS s hs t).mp ⟨hst, htt'.1.trans (hts.trans hs's.1)⟩
  exact block_eq_of_common_member h.pairwiseDisjoint hS hT htS ht

end KosarajuInternal

open KosarajuInternal

variable {V : Type u} [BEq V] [Hashable V] [LawfulBEq V] [DecidableEq V]

/-- **Kosaraju's algorithm computes the strongly connected components in condensation order.**
Let the vertices have decidable equality and be hashable, with a Boolean equality test that
agrees with equality, and let $G$ be a directed adjacency graph. Kosaraju's algorithm
(`kosarajuSCCs`) computes the decreasing finish order $\pi$ of the left-first depth-first search
of $G$ whose roots are the vertices in the vertex order of $G$, then runs the left-first
depth-first search of the transpose graph $G^{\mathsf{T}}$ whose roots are the vertices in the
order $\pi$, a root already visited starting no new search, and returns the discovery order of
that search split before each vertex it discovers without a parent: one block for each tree of
its depth-first forest, in the order in which the trees are grown, each block listing the vertices
of its tree in discovery order. Let $C_0, \dots, C_{k-1}$ be the blocks returned. Then:

* they form an SCC partition of $G$: every block is nonempty and contains no vertex twice, blocks
  at different positions are disjoint, every vertex of $G$ lies in some block, two vertices lie
  in a common block exactly when they are strongly connected (each is reachable from the other),
  and for every vertex $m$ of a block $C_i$, the vertices strongly connected to $m$ are exactly
  those of $C_i$;
* their condensation is acyclic: if some vertex of $C_i$ reaches some vertex of $C_j$ and some
  vertex of $C_j$ reaches some vertex of $C_i$, then $C_i = C_j$;
* they are listed in a topological order of the condensation: if $G$ has an edge from a vertex
  of $C_i$ to a vertex of $C_j$, then $i \le j$.

Source: M. Sharir, "A strong-connectivity algorithm and its applications in data flow
analysis", *Computers & Mathematics with Applications* 7(1) (1981), 67–72.

Source: T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
3rd ed., MIT Press (2009), Section 22.5. -/
theorem kosarajuSCCs_correct (graph : DirectedAdjacency V) :
    IsSCCPartition graph (kosarajuSCCs graph) ∧
      CondensationAcyclic graph (kosarajuSCCs graph) ∧
      ∀ (i j : ℕ) (hi : i < (kosarajuSCCs graph).length) (hj : j < (kosarajuSCCs graph).length),
        ∀ u ∈ (kosarajuSCCs graph)[i], ∀ v ∈ (kosarajuSCCs graph)[j], graph.Edge u v → i ≤ j := by
  have hnd := kosarajuSCCs_flatten_nodup graph
  have hflat := kosarajuSCCs_flatten graph
  have hpart : IsSCCPartition graph (kosarajuSCCs graph) := by
    refine ⟨?_, (List.nodup_flatten.mp hnd).1, (List.nodup_flatten.mp hnd).2, ?_, ?_, ?_⟩
    · intro B hB
      obtain ⟨r, rest, rfl, _, _⟩ := kosarajuSCCs_shape graph B hB
      exact List.cons_ne_nil r rest
    · intro v
      rw [hflat]
      exact ⟨fun _ => graph.vertices_complete v, fun _ => mem_dfsAll_preorder _ v⟩
    · intro u v
      constructor
      · rintro ⟨B, hB, hu, hv⟩
        obtain ⟨r, rest, rfl, _, _⟩ := kosarajuSCCs_shape graph B hB
        exact ((mem_block_iff_stronglyConnected graph hB u).mp hu).symm.trans
          ((mem_block_iff_stronglyConnected graph hB v).mp hv)
      · intro huv
        have hv : v ∈ (kosarajuSCCs graph).flatten := hflat ▸ mem_dfsAll_preorder _ v
        obtain ⟨B, hB, hvB⟩ := List.mem_flatten.mp hv
        obtain ⟨r, rest, rfl, _, _⟩ := kosarajuSCCs_shape graph B hB
        have hrv := (mem_block_iff_stronglyConnected graph hB v).mp hvB
        exact ⟨_, hB, (mem_block_iff_stronglyConnected graph hB u).mpr (hrv.trans huv.symm),
          hvB⟩
    · intro B hB m hm v
      obtain ⟨r, rest, rfl, _, _⟩ := kosarajuSCCs_shape graph B hB
      have hrm := (mem_block_iff_stronglyConnected graph hB m).mp hm
      rw [mem_block_iff_stronglyConnected graph hB v]
      exact ⟨fun hmv => hrm.trans hmv, fun hrv => hrm.symm.trans hrv⟩
  refine ⟨hpart, condensationAcyclic_of_isSCCPartition hpart, ?_⟩
  intro i j hi hj u hu v hv huv
  by_contra hji
  have hji' : j < i := Nat.lt_of_not_le hji
  have hnum := dfsAll_isDFSNumbering (secondPass graph)
  rcases hnum.edge_cases v u (secondPass_edge.mpr huv) with hanc | hlt
  · -- an edge of the transpose that stays in a tree: `u` lies in the block of `v`
    obtain ⟨r, rest, hBj, _, _⟩ := kosarajuSCCs_shape graph _ (List.getElem_mem hj)
    have hBj' : r :: rest ∈ kosarajuSCCs graph := hBj ▸ List.getElem_mem hj
    have hrv := (mem_block_iff_treeAncestor graph hBj' v).mp (hBj ▸ hv)
    have huj : u ∈ (kosarajuSCCs graph)[j] := by
      rw [hBj]
      exact (mem_block_iff_treeAncestor graph hBj' u).mpr (hrv.trans hanc)
    exact lt_irrefl _ (idxOf_flatten_lt hnd hj hi hji' huj hu)
  · -- otherwise `u` is discovered before `v`, so its block does not come after that of `v`
    have hlt' : (dfsAll (secondPass graph)).preorder.idxOf u <
        (dfsAll (secondPass graph)).preorder.idxOf v := hlt
    have := idxOf_flatten_lt hnd hj hi hji' hv hu
    rw [hflat] at this
    omega

end Cslib.Algorithms.Lean.StronglyConnectedComponents
