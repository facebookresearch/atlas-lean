/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.StableXSets.Characterization
import Mathlib.Tactic.FinCases

/-!
# A tree endorsed but not displayed

The two children of the root each lead to one leaf and to a shared hybrid. The hybrid feeds
a cherry. Choosing opposite copies of the two members of that cherry splits it in the
endorsed tree, but no embedded tree can split it.

## References

* Katharina T. Huber and Guillaume E. Scholz, "Phylogenetic networks that are their own
  fold-ups", arXiv (2018), Section 3 (Lemma 3.1), Section 4 (Lemma 4.1, Theorem 4.2) and
  Section 5 (Theorem 5.1), <https://doi.org/10.48550/arXiv.1804.01841>
  Published version: Advances in Applied Mathematics 113 (2020) 101959,
  <https://doi.org/10.1016/j.aam.2019.101959> (not read; unverified).
-/

@[expose] public section

namespace StablePhylogenetics.Network

open DAGUnfolding
open Domains.Biology.Phylogenetics.ConsensusMonotonicity (Hierarchy)

namespace SharedCherry

/-- Vertex `3` is the parent of taxa `2,3`. Its incoming hybrid is reached from both
`1` and `2`, whose other children are the leaves labelled `0` and `1`. -/
def net : Network (Fin 8) (Fin 4) :=
  let labels := ![none, none, none, none, some 0, some 1, some 2, some 3]
  let rows : Fin 8 → Multiset (Fin 8) := ![{1, 2}, {4, 3}, {5, 3}, {6, 7}, 0, 0, 0, 0]
  flat (Branching.ofForwardRows labels rows (by decide)) 0

private theorem phylo : net.SemiResolved := by
  have hr := net.dag.reachable_of_numbering net.root (by decide)
  have hp : net.IsPhylogenetic := flat_phylogenetic net.dag 0 hr (by decide) (by decide)
    (by decide) (by decide) (by unfold ExistsUnique; decide) (by decide)
  exact ⟨hp, by unfold HasSemiResolvedDegrees; decide⟩

private theorem terminal (v : Fin 8) : net.HasTerminal v ↔ v = 3 := by
  have empty (t : Fin 8) : ¬Nonempty (net.stack t) := fun ⟨k⟩ ↦ nomatch k
  revert v
  simp only [HasTerminal, empty, false_or]
  decide

private abbrev tree (v : Fin 8) : net.Vertex := .inl v

private abbrev hybrid : net.Vertex := .inr (.inl ⟨3, (terminal 3).mpr rfl⟩)

private theorem arc_index {V X : Type*} {G : Network V X} {u v : V} :
    Nonempty (Fin (multiplicity G.dag u v)) ↔ v ∈ G.dag.next u := by
  classical
  exact Fin.pos_iff_nonempty.symm.trans Multiset.count_pos

private theorem step (u v : Fin 8) (edge : v ∈ net.dag.next u) :
    net.Adj (tree u) (if v = 3 then hybrid else tree v) := by
  obtain ⟨i⟩ := (arc_index (G := net)).mpr edge
  have ha : net.Adj (tree u) (net.portVertex ⟨v, none⟩) :=
    (net.adj_port_iff u v none).mpr ⟨i, rfl⟩
  by_cases hv : v = 3
  · subst v
    simpa [portVertex, (terminal 3).mpr rfl, hybrid] using ha
  · simpa [portVertex, mt (terminal v).mp hv, hv, tree] using ha

private def routes : Fin 4 → List net.Vertex :=
  ![[tree 0, tree 1, tree 4], [tree 0, tree 2, tree 5],
    [tree 0, tree 1, hybrid, tree 3, tree 6], [tree 0, tree 2, hybrid, tree 3, tree 7]]

private def selection : net.XSet where
  fan := {
    top := 0
    route := routes
    chain := by
      have a : net.Adj (tree 0) (tree 1) := step 0 1 (by decide)
      have b : net.Adj (tree 0) (tree 2) := step 0 2 (by decide)
      intro x
      fin_cases x
      · exact .cons_cons a (.cons_cons (step 1 4 (by decide)) (.singleton _))
      · exact .cons_cons b (.cons_cons (step 2 5 (by decide)) (.singleton _))
      · exact .cons_cons a (.cons_cons (step 1 3 (by decide))
          (.cons_cons rfl (.cons_cons (step 3 6 (by decide)) (.singleton _))))
      · exact .cons_cons b (.cons_cons (step 2 3 (by decide))
          (.cons_cons rfl (.cons_cons (step 3 7 (by decide)) (.singleton _))))
    start := by intro x; fin_cases x <;> rfl
    finish := by
      intro x
      fin_cases x
      · exact ⟨4, rfl, rfl⟩
      · exact ⟨5, rfl, rfl⟩
      · exact ⟨6, rfl, rfl⟩
      · exact ⟨7, rfl, rfl⟩
    fork := ⟨0, 1, tree 1, tree 2, fun e ↦ (by decide : (1 : Fin 8) ≠ 2) (Sum.inl.inj e),
      ⟨[tree 4], rfl⟩, ⟨[tree 5], rfl⟩⟩ }
  stem := []
  start := rfl
  chain := .singleton _

private theorem split_cluster (T : Hierarchy (Fin 4)) (h : selection.Endorses T) :
    ({0, 2} : Finset (Fin 4)) ∈ T.val := by
  let a : selection.fan.Occurrence := ⟨([tree 0], 1), 0, [tree 4], rfl⟩
  refine (h _).mpr ⟨a, fun x ↦ ?_⟩
  change x ∈ ({0, 2} : Finset (Fin 4)) ↔ [tree 0, tree 1] <+: routes x
  fin_cases x <;> simp [routes, tree, List.prefix_iff_eq_take]

private theorem parent {p : net.Vertex} {v : Fin 8} (hv : v ≠ 3) (ha : net.Adj p (tree v)) :
    ∃ u, p = tree u ∧ v ∈ net.dag.next u := by
  rcases p with u | t | ⟨_, k⟩
  · have e : net.portVertex ⟨v, none⟩ = tree v := by
      simp [portVertex, mt (terminal v).mp hv, tree]
    rw [← e] at ha
    obtain ⟨i, _⟩ := (net.adj_port_iff u v none).mp ha
    exact ⟨u, rfl, (arc_index (G := net)).mp ⟨i⟩⟩
  · exact (hv ((Sum.inl.inj ha).trans ((terminal t.val).mp t.property))).elim
  · exact nomatch k

private theorem last (F : net.Fan) (x : Fin 4) (v : Fin 8) (e : net.dag.label v = some x) :
    (F.route x).getLast? = some (tree v) := by
  obtain ⟨t, ht, hl⟩ := F.finish x
  rwa [(phylo.taxa x).unique e hl]

private def outside (p : net.Vertex) : Prop := ∃ v, p = tree v ∧ v ≠ 3 ∧ v < 6

private theorem outside_path (F : net.Fan) (x : Fin 4) (hx : x = 0 ∨ x = 1) :
    ∀ p ∈ F.route x, outside p := by
  apply List.IsChain.backwards_induction outside _ (F.chain x)
  · rintro p q ha ⟨v, rfl, hv, hlt⟩
    obtain ⟨u, rfl, hu⟩ := parent hv ha
    have stepOutside : ∀ a b : Fin 8, b ∈ net.dag.next a → b ≠ 3 → b < 6 → a ≠ 3 ∧ a < 6 := by
      decide
    exact ⟨u, rfl, stepOutside u v hu hv hlt⟩
  · intro ne
    have he := List.getLast?_eq_some_getLast ne
    rcases hx with rfl | rfl
    · exact ⟨4, Option.some.inj (he.symm.trans (last F 0 4 rfl)), by decide⟩
    · exact ⟨5, Option.some.inj (he.symm.trans (last F 1 5 rfl)), by decide⟩

private theorem cherry_path (F : net.Fan) (x : Fin 4) (v : Fin 8) (hv : v = 6 ∨ v = 7)
    (hl : net.dag.label v = some x) : tree 3 ∈ F.route x := by
  have htop : F.top < 6 := by
    obtain ⟨l, e⟩ := List.head?_eq_some_iff.mp (F.start 0)
    obtain ⟨a, ea, _, ha⟩ := outside_path F 0 (.inl rfl) (tree F.top) (by simp [e, tree])
    exact (Sum.inl.inj ea).symm ▸ ha
  have hm : tree v ∈ F.route x := by
    rw [← List.dropLast_append_getLast? _ (last F x v hl)]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  rcases F.predecessor x _ hm with he | ⟨p, hp, ha⟩
  · have e := Sum.inl.inj he
    omega
  obtain ⟨u, rfl, hu⟩ := parent (by omega) ha
  have par : ∀ a b : Fin 8, b ∈ net.dag.next a → b = 6 ∨ b = 7 → a = 3 := by decide
  exact par u v hu hv ▸ hp

private theorem forced_cherry (T : Hierarchy (Fin 4)) (h : net.Displays T) :
    ({2, 3} : Finset (Fin 4)) ∈ T.val := by
  obtain ⟨F, _, he⟩ := h
  have hc := cherry_path F 2 6 (.inl rfl) rfl
  have hd := cherry_path F 3 7 (.inr rfl) rfl
  refine (he _).mpr ⟨3, ⟨2, hc⟩, fun x ↦ ?_⟩
  by_cases hx : x = 0 ∨ x = 1
  · refine ⟨fun hm ↦ ?_, fun hv ↦ ?_⟩
    · rcases hx with rfl | rfl <;> contradiction
    · obtain ⟨v, e, hn, _⟩ := outside_path F x hx _ hv
      exact (hn (Sum.inl.inj e).symm).elim
  · have h23 : x = 2 ∨ x = 3 := by omega
    rcases h23 with rfl | rfl
    · exact iff_of_true (by decide) hc
    · exact iff_of_true (by decide) hd

/-- Selecting the two copies of the cherry on opposite sides gives a tree containing
`{0,2}`. Every displayed tree contains `{2,3}`, which overlaps it without nesting. -/
theorem endorsed_not_displayed :
    net.SemiResolved ∧ (net.dag.next net.root).card = 2 ∧
      ∃ (T : Hierarchy (Fin 4)) (C : net.XSet), C.Endorses T ∧ ¬net.Displays T := by
  obtain ⟨T, ht⟩ := selection.exists_endorsed phylo.toIsPhylogenetic
  refine ⟨phylo, by decide, T, selection, ht, fun hd ↦ ?_⟩
  have lam := T.property.2.2.2 _ (split_cluster T ht) _ (forced_cherry T hd)
  exact (by decide : ¬ (({0, 2} : Finset (Fin 4)) ⊆ {2, 3} ∨
    ({2, 3} : Finset (Fin 4)) ⊆ {0, 2} ∨ Disjoint ({0, 2} : Finset (Fin 4)) {2, 3})) lam

end SharedCherry

/-- **Displayed and base trees via X-sets.** Let `N` be a phylogenetic network on at least
three taxa, with two children at the root and at each non-leaf tree vertex. Every embedding
of a rooted phylogenetic tree `T` gives an endorsement with the same paths below its root.
The four-taxon network `SharedCherry.net` witnesses that endorsement alone does not imply
display. If `N` is stable, isomorphic pendant trees correspond to equal tree endpoints,
and `N` displays `T` exactly when some selection endorsing `T` projects injectively to the
pendant types. For `T` to be a base tree the corresponding condition is bijectivity.

The taxon bound and root degree specify the setting. The general path results above need
only two taxa and allow any root degree of at least two.

Source: Katharina T. Huber and Guillaume E. Scholz, "Phylogenetic networks that are their own
fold-ups", arXiv (2018), Section 3 (Lemma 3.1), Section 4 (Lemma 4.1, Theorem 4.2) and
Section 5 (Theorem 5.1), <https://doi.org/10.48550/arXiv.1804.01841>
Published version: Advances in Applied Mathematics 113 (2020) 101959,
<https://doi.org/10.1016/j.aam.2019.101959> (not read; unverified). -/
theorem displayed_and_base_trees_via_x_sets {V X : Type*} [Fintype X]
    (N : Network V X) (h : N.SemiResolved) (_taxa : 3 ≤ Fintype.card X)
    (_root : (N.dag.next N.root).card = 2) (T : Hierarchy X) :
    (∀ F : N.Fan, F.Subdivision T → ∃ C : N.XSet, C.fan = F ∧ C.Endorses T) ∧
    (SharedCherry.net.SemiResolved ∧ (SharedCherry.net.dag.next SharedCherry.net.root).card = 2 ∧
      ∃ (U : Hierarchy (Fin 4)) (D : SharedCherry.net.XSet),
        D.Endorses U ∧ ¬SharedCherry.net.Displays U) ∧
    (N.Stable h →
      (∀ v w, (N.dag.unfold v).Isomorphic (N.dag.unfold w) ↔ v = w) ∧
      (N.Displays T ↔ ∃ C : N.XSet, C.Endorses T ∧ Function.Injective (C.fan.projection h)) ∧
      (N.IsBaseTree T ↔ ∃ C : N.XSet, C.Endorses T ∧ Function.Bijective (C.fan.projection h))) :=
  ⟨fun _ hf ↦ hf.endorsed h.toIsPhylogenetic, SharedCherry.endorsed_not_displayed, fun hs ↦
    ⟨pendant_isomorphic_iff h hs, displays_iff h hs T, isBaseTree_iff h hs T⟩⟩

end StablePhylogenetics.Network
