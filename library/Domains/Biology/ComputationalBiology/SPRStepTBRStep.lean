/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRDistanceShared
public import MathlibExt.Combinatorics.SimpleGraph.UnrootedTreeSPR
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport
import CSLibExt.Bioinformatics.Phylogenetics.TreeBridge
import Domains.Biology.ComputationalBiology.TBRAgreementForest

/-!
# Every subtree prune and regraft is a tree bisection and reconnection

`UnrootedBinaryTree.IsSPRStep` describes an SPR move by operations on the edges of the tree, and
`IsTBRStep` describes a TBR move by a common edge split and agreement of the two restrictions.
A tree obtained by one SPR move is also obtained by one TBR move, at the split of the cut edge.

## Main results

* `UnrootedBinaryTree.IsSPRStep.isTBRStep`
-/

public section

open SimpleGraph
open Cslib.Bioinformatics.Phylogenetics.Splits
open Cslib.Bioinformatics.Phylogenetics.NeighborJoining
open Cslib.Bioinformatics.Phylogenetics.TreeBridge
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

namespace MathlibExt.Biology.Phylogenetics.UnrootedTreeCount.UnrootedBinaryTree

/-! ### Walks after a regraft and after a suppression -/

section Walks

variable {V : Type} {G : SimpleGraph V}

/-- Subdividing `ab` by `none` and hanging `v` from it turns a walk into one that meets `none`
only if the walk used `ab`. -/
private theorem exists_walk_regraft {a b : V} (v : V) {x y : V} (w : G.Walk x y) :
    ∃ p : ((G.deleteEdges {s(a, b)}).map Function.Embedding.some ⊔
        fromEdgeSet {s(some a, none), s(some b, none), s(some v, none)}).Walk (some x) (some y),
      ∀ z ∈ p.support, (∃ t ∈ w.support, z = some t) ∨ z = none ∧ a ∈ w.support := by
  induction w with
  | nil => exact ⟨.nil, by simp⟩
  | @cons x z y h w ih =>
    obtain ⟨p, hp⟩ := ih
    by_cases he : s(x, z) = s(a, b)
    · have hx : x = a ∨ x = b := by grind
      have hz : z = a ∨ z = b := by grind
      have ha : a ∈ (Walk.cons h w).support := by
        rw [Walk.support_cons]
        rcases hx with rfl | rfl
        · simp
        · rcases hz with rfl | rfl
          · simp
          · exact (h.ne rfl).elim
      refine ⟨.cons (v := none) ?_ (.cons (v := some z) ?_ p), fun t ht => ?_⟩
      · rcases hx with rfl | rfl <;> simp [fromEdgeSet_adj]
      · rcases hz with rfl | rfl <;> simp [fromEdgeSet_adj]
      · simp only [Walk.support_cons, List.mem_cons] at ht ⊢
        rcases ht with rfl | rfl | ht
        · exact .inl ⟨x, by simp, rfl⟩
        · exact .inr ⟨rfl, by simpa using ha⟩
        · rcases hp t ht with ⟨r, hr, rfl⟩ | ⟨rfl, hr⟩
          · exact .inl ⟨r, .inr hr, rfl⟩
          · exact .inr ⟨rfl, .inr hr⟩
    · refine ⟨.cons (v := some z) ?_ p, fun t ht => ?_⟩
      · exact .inl ((map_adj _ _ _ _).mpr ⟨x, z, deleteEdges_adj.mpr ⟨h, he⟩, rfl, rfl⟩)
      · simp only [Walk.support_cons, List.mem_cons] at ht ⊢
        rcases ht with rfl | ht
        · exact .inl ⟨x, by simp, rfl⟩
        · rcases hp t ht with ⟨r, hr, rfl⟩ | ⟨rfl, hr⟩
          · exact .inl ⟨r, .inr hr, rfl⟩
          · exact .inr ⟨rfl, .inr hr⟩

/-- Joining the two neighbors `c`, `d` of `u` allows a walk to avoid `u`: it starts at its first
vertex, or at any neighbor of `u` if that vertex is `u`. -/
private theorem exists_walk_suppress {u c d : V} (hu : G.neighborSet u = {c, d}) {x y : V}
    (hy : y ≠ u) (w : G.Walk x y) (s : V) (hs : s = x ∧ x ≠ u ∨ x = u ∧ G.Adj u s) :
    ∃ p : (G ⊔ edge c d).Walk s y, ∀ z ∈ p.support, (z = s ∨ z ∈ w.support) ∧ z ≠ u := by
  induction w generalizing s with
  | nil =>
    obtain ⟨rfl, hx⟩ := hs.resolve_right fun h => hy h.1
    exact ⟨.nil, by simpa using hx⟩
  | @cons x m y h w ih =>
    rcases hs with ⟨rfl, hx⟩ | ⟨rfl, hs⟩
    · by_cases hm : m = u
      · subst m
        obtain ⟨p, hp⟩ := ih hy s (.inr ⟨rfl, h.symm⟩)
        exact ⟨p, fun z hz => ⟨(hp z hz).1.imp_right (by simp +contextual), (hp z hz).2⟩⟩
      · obtain ⟨p, hp⟩ := ih hy m (.inl ⟨rfl, hm⟩)
        refine ⟨.cons (.inl h) p, fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨.inl rfl, hx⟩
        · refine ⟨.inr ?_, (hp z hz).2⟩
          rcases (hp z hz).1 with rfl | hz <;> simp [*]
    · obtain ⟨p, hp⟩ := ih hy m (.inl ⟨rfl, h.ne'⟩)
      have hw : ∀ z ∈ p.support, (z = s ∨ z ∈ (Walk.cons h w).support) ∧ z ≠ x := fun z hz => by
        refine ⟨.inr ?_, (hp z hz).2⟩
        rcases (hp z hz).1 with rfl | hz <;> simp [*]
      by_cases he : s = m
      · subst m
        exact ⟨p, hw⟩
      · have hsm : s ∈ ({c, d} : Set V) := hu ▸ hs
        have hmm : m ∈ ({c, d} : Set V) := hu ▸ h
        refine ⟨.cons (v := m) (.inr ?_) p, fun z hz => ?_⟩
        · rw [edge_adj]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hsm hmm
          grind
        · rcases List.mem_cons.mp hz with rfl | hz
          · exact ⟨.inl rfl, hs.ne'⟩
          · exact hw z hz

/-- A walk avoiding `u` pulls back along a bijection onto the other vertices. -/
private theorem exists_walk_comap {W : Type} {u : V} (e : W ≃ {z : V // z ≠ u}) {x y : V}
    (p : G.Walk x y) (hp : ∀ z ∈ p.support, z ≠ u) {s t : W} (hs : (e s).val = x)
    (ht : (e t).val = y) :
    ∃ q : ((G.induce {z | z ≠ u}).comap e).Walk s t, ∀ z ∈ q.support, (e z).val ∈ p.support := by
  induction p generalizing s with
  | nil =>
    obtain rfl : s = t := e.injective (Subtype.ext (hs.trans ht.symm))
    exact ⟨.nil, by simp [hs]⟩
  | @cons x m y h p ih =>
    have hm : m ≠ u := hp m (by simp)
    obtain ⟨q, hq⟩ := ih (fun z hz => hp z (by simp [hz])) (s := e.symm ⟨m, hm⟩) (by simp) ht
    refine ⟨.cons (v := e.symm ⟨m, hm⟩) ?_ q, fun z hz => ?_⟩
    · subst x
      simpa using h
    · rcases List.mem_cons.mp hz with rfl | hz
      · simp [hs]
      · simp [hq z hz]

end Walks

/-! ### Splits and quartets -/

section Splits

variable {X : Type} [Fintype X] [DecidableEq X] {T S : UnrootedBinaryTree X}

omit [DecidableEq X] in
private theorem edgeSide_nonempty {u v : T.V} (h : T.G.Adj u v) : (edgeSide T u v).Nonempty := by
  classical
  have : Nontrivial T.V := ⟨u, v, h.ne⟩
  obtain ⟨w, hw⟩ := T.isTree.exists_vert_degree_one_of_nontrivial
  let a := T.label.symm ⟨w, hw⟩
  have he : edgeSide T u v ∈ splitSet T a := by
    rw [splitSet_eq_edgeSplits]
    exact Finset.mem_image.mpr ⟨(u, v), by simpa using h, rfl⟩
  rcases Finset.mem_union.mp he with hc | hc
  · exact ((isBinaryHierarchy_clusterSet T a).2.1 _ hc).1
  · obtain ⟨C, hC, he⟩ := Finset.mem_image.mp hc
    exact ⟨a, he ▸ Finset.mem_compl.mpr (notMem_of_mem_clusterSet T a hC)⟩

/-- If every quartet of `T` on `L` is one of `S`, the two trees have the same quartets on `L`. -/
private theorem restrictionsAgree_of_imp {L : Finset X}
    (h : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, ∀ d ∈ L,
      DisplaysQuartet T a b c d → DisplaysQuartet S a b c d) :
    RestrictionsAgree T S L := by
  intro a ha b hb c hc d hd hn
  refine ⟨h a ha b hb c hc d hd, fun ⟨C, hC, hSa, hSb, hSc, hSd⟩ => ?_⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hn
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := hn
  -- The splits `ac | bd` and `ad | bc` are not compatible with the split `C`.
  have no : ∀ c ∈ L, ∀ d ∈ L, c ∉ C → d ∉ C → ¬ DisplaysQuartet T a c b d := by
    intro c hc d hd hSc hSd hT
    obtain ⟨D, hD, h₁, h₂, h₃, h₄⟩ := h a ha c hc b hb d hd hT
    rcases compatible_of_mem_edgeSplits hC hD with h | h | h | h <;>
      rw [Finset.disjoint_left] at h
    · exact h hSa h₁
    · exact h hSb (Finset.mem_compl.mpr h₃)
    · exact h (Finset.mem_compl.mpr hSc) h₂
    · exact h (Finset.mem_compl.mpr hSd) (Finset.mem_compl.mpr h₄)
  have hq : ({a, b, c, d} : Finset X) ∈ quartets :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [hab, hac, had, hbc, hbd, hcd]⟩
  obtain ⟨ρ, hρ, B, hB, hqB⟩ := exists_induces T hq
  have hcard : (({a, b, c, d} : Finset X) ∩ B).card = 2 := by
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hρ
    obtain ⟨hE, hE'⟩ := Finset.mem_powersetCard.mp hE
    rcases Finset.mem_insert.mp hqB with h | h
    · rw [h, hE']
    · rw [Finset.mem_singleton.mp h, Finset.card_sdiff_of_subset hE, hE',
        (Finset.mem_powersetCard.mp hq).2]
  have hB' := compl_mem_edgeSplits hB
  by_cases h₁ : a ∈ B <;> by_cases h₂ : b ∈ B <;> by_cases h₃ : c ∈ B <;> by_cases h₄ : d ∈ B <;>
    simp [Finset.insert_inter_of_mem, Finset.insert_inter_of_notMem, h₁, h₂, h₃, h₄, hab, hac, had,
      hbc, hbd, hcd] at hcard
  · exact ⟨B, hB, h₁, h₂, h₃, h₄⟩
  · exact (no c hc d hd hSc hSd ⟨B, hB, h₁, h₃, h₂, h₄⟩).elim
  · exact (no d hd c hc hSd hSc ⟨B, hB, h₁, h₄, h₂, h₃⟩).elim
  · exact (no d hd c hc hSd hSc ⟨Bᶜ, hB', by simpa, by simpa, by simpa, by simpa⟩).elim
  · exact (no c hc d hd hSc hSd ⟨Bᶜ, hB', by simpa, by simpa, by simpa, by simpa⟩).elim
  · exact ⟨Bᶜ, hB', by simpa, by simpa, by simpa, by simpa⟩

end Splits

/-- **Every SPR is a TBR.** Let $T$ and $T'$ be unrooted binary phylogenetic trees on the same
finite set $X$ of taxa. If $T'$ is obtained from $T$ by one subtree prune and regraft, up to
label-preserving isomorphism, then $T'$ is obtained from $T$ by one tree bisection and
reconnection: some set $A$ of taxa is a side of an edge of both trees, and $T$ and $T'$ display the
same quartets on $A$ and the same quartets on its complement.

Source: [B. L. Allen and M. Steel, *Subtree transfer operations and their induced metrics on
evolutionary trees*, Ann. Comb. 5 (2001), 1–15 (Definitions 2.2 and 2.3 (p. 3), caption of
Figure 2 (p. 4) and Lemma 2.7(1) (p. 5))][allenSteel2001subtree]. -/
theorem IsSPRStep.isTBRStep {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
    (h : T.IsSPRStep T') : IsTBRStep T T' := by
  classical
  obtain ⟨u, v, a, b, huv, -, -, c, d, -, hu, S, e, hS, hl, hiso⟩ := h
  have hsplits : edgeSplits T' = edgeSplits S := by
    obtain ⟨x, -⟩ := edgeSide_nonempty huv
    rw [← splitSet_eq_edgeSplits T' x, ← splitSet_eq_edgeSplits S x, splitSet, splitSet,
      clusterSet_eq_of_iso hiso x]
  -- Spans of leaves that stay joined after the cut, before and after the move.
  have hspan : ∀ A : Finset X, (∀ x ∈ A, ∀ y ∈ A,
      (T.G.deleteEdges {s(u, v)}).Reachable (T.label x) (T.label y)) → ∀ z ∈ spanVerts S A,
      (∃ t ∈ spanVerts T A, (e z).val = some t) ∨ (e z).val = none ∧ a ∈ spanVerts T A := by
    rintro A hA z ⟨x, hx, y, hy, q, hq, hz⟩
    obtain ⟨w, hw⟩ := (hA x hx y hy).exists_isPath
    have hsub : ∀ t ∈ w.support, t ∈ spanVerts T A := fun t ht =>
      ⟨x, hx, y, hy, w.mapLe (deleteEdges_le _), hw.mapLe _, by simpa using ht⟩
    obtain ⟨p, hp⟩ := exists_walk_regraft (a := a) (b := b) v w
    obtain ⟨p', hp'⟩ := exists_walk_suppress hu (hl y ▸ (e (S.label y)).property) p _
      (.inl ⟨rfl, hl x ▸ (e (S.label x)).property⟩)
    have hr := exists_walk_comap e p' (fun z hz => (hp' z hz).2) (hl x) (hl y)
    rw [← hS] at hr
    obtain ⟨r, hr⟩ := hr
    rw [(S.isTree.existsUnique_path _ _).unique hq r.toPath.property] at hz
    have hz : (e z).val ∈ p.support := by
      rcases (hp' _ (hr z (r.support_toPath_subset_support hz))).1 with h | h
      · rw [h]
        exact p.start_mem_support
      · exact h
    exact (hp _ hz).imp (fun ⟨t, ht, h⟩ => ⟨t, hsub t ht, h⟩) fun ⟨h, ht⟩ => ⟨h, hsub a ht⟩
  have hdisj : ∀ A B : Finset X, (∀ x ∈ A, ∀ y ∈ A,
      (T.G.deleteEdges {s(u, v)}).Reachable (T.label x) (T.label y)) → (∀ x ∈ B, ∀ y ∈ B,
      (T.G.deleteEdges {s(u, v)}).Reachable (T.label x) (T.label y)) →
      A.Nonempty → B.Nonempty → (∃ C ∈ edgeSplits T, A ⊆ C ∧ B ⊆ Cᶜ) →
      ∃ C ∈ edgeSplits S, A ⊆ C ∧ B ⊆ Cᶜ := by
    intro A B hA hB ha hb hC
    have hT := (disjoint_spanVerts_iff_exists_split ha hb).mpr hC
    refine (disjoint_spanVerts_iff_exists_split ha hb).mp (Set.disjoint_left.mpr fun z hz hz' => ?_)
    rw [Set.disjoint_left] at hT
    rcases hspan A hA z hz with ⟨t, ht, h⟩ | ⟨h, ht⟩ <;>
      rcases hspan B hB z hz' with ⟨t', ht', h'⟩ | ⟨h', ht'⟩
    · obtain rfl : t = t' := Option.some_injective _ (h.symm.trans h')
      exact hT ht ht'
    · simp [h] at h'
    · simp [h] at h'
    · exact hT ht ht'
  -- Each side of the cut edge stays joined.
  have hv : ∀ x, x ∈ edgeSide T u v ↔ (T.G.deleteEdges {s(u, v)}).Reachable (T.label x) v := by
    intro x
    rw [edgeSide_eq_side T huv, side, Finset.mem_filter, Sym2.eq_swap]
    simp
  have hu' : ∀ x, x ∈ (edgeSide T u v)ᶜ ↔
      (T.G.deleteEdges {s(u, v)}).Reachable (T.label x) u := by
    intro x
    rw [compl_edgeSide T huv, edgeSide_eq_side T huv.symm, side, Finset.mem_filter]
    simp
  have hA : ∀ x ∈ edgeSide T u v, ∀ y ∈ edgeSide T u v,
      (T.G.deleteEdges {s(u, v)}).Reachable (T.label x) (T.label y) :=
    fun x hx y hy => ((hv x).mp hx).trans ((hv y).mp hy).symm
  have hB : ∀ x ∈ (edgeSide T u v)ᶜ, ∀ y ∈ (edgeSide T u v)ᶜ,
      (T.G.deleteEdges {s(u, v)}).Reachable (T.label x) (T.label y) :=
    fun x hx y hy => ((hu' x).mp hx).trans ((hu' y).mp hy).symm
  have hside : edgeSide T u v ∈ edgeSplits T :=
    Finset.mem_image.mpr ⟨(u, v), by simpa using huv, rfl⟩
  have hagree : ∀ L : Finset X, (∀ x ∈ L, ∀ y ∈ L,
      (T.G.deleteEdges {s(u, v)}).Reachable (T.label x) (T.label y)) →
      RestrictionsAgree T T' L := by
    intro L hL
    refine restrictionsAgree_of_imp fun a ha b hb c hc d hd ⟨C, hC, h₁, h₂, h₃, h₄⟩ => ?_
    obtain ⟨D, hD, h, h'⟩ := hdisj {a, b} {c, d} (by simp_all) (by simp_all) (by simp) (by simp)
      ⟨C, hC, by simp [Finset.insert_subset_iff, *], by simp [Finset.insert_subset_iff, *]⟩
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_compl] at h h'
    exact ⟨D, hsplits ▸ hD, h.1, h.2, h'.1, h'.2⟩
  refine ⟨edgeSide T u v, hside, ?_, hagree _ hA, hagree _ hB⟩
  obtain ⟨C, hC, h, h'⟩ := hdisj _ _ hA hB (edgeSide_nonempty huv)
    (compl_edgeSide T huv ▸ edgeSide_nonempty huv.symm) ⟨_, hside, subset_rfl, subset_rfl⟩
  rw [hsplits, h.antisymm (Finset.compl_subset_compl.mp h')]
  exact hC

end MathlibExt.Biology.Phylogenetics.UnrootedTreeCount.UnrootedBinaryTree
