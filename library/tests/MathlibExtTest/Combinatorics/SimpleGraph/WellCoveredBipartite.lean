/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.WellCoveredBipartite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fintype.Pi

namespace WellCoveredBipartiteTest
open SimpleGraph SimpleGraph.WellCovered

private def pairs (n : ℕ) : (cycleGraph (n + 2)).Subgraph where
  verts := Set.univ
  Adj a b := (cycleGraph (n + 2)).Adj a b ∧ a.val / 2 = b.val / 2
  adj_sub := And.left
  edge_vert := fun _ => trivial
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
private instance (n : ℕ) : DecidableRel (pairs n).Adj := fun a b =>
  inferInstanceAs (Decidable ((cycleGraph (n + 2)).Adj a b ∧ a.val / 2 = b.val / 2))
private theorem matched4 : (pairs 2).IsPerfectMatching := by
  apply Subgraph.isPerfectMatching_iff.mpr
  unfold ExistsUnique
  decide +kernel
private theorem matched6 : (pairs 4).IsPerfectMatching := by
  apply Subgraph.isPerfectMatching_iff.mpr
  unfold ExistsUnique
  decide +kernel
private theorem bip (k : ℕ) (h : Even k) : (cycleGraph k).IsBipartite :=
  ⟨recolorOfEquiv _ finTwoEquiv.symm (cycleGraph.bicoloring_of_even k h)⟩

-- The square passes even though its perfect matching is not unique.
example : Uniform (cycleGraph 4) :=
  (checkAcross_iff (bip 4 (by decide)) matched4).mp (by decide +kernel)

-- On the six-cycle 0–1 is matched, but its other neighbors 5 and 2 are not adjacent.
example : ¬ Uniform (cycleGraph 6) := by
  intro h
  have pass := (checkAcross_iff (bip 6 (by decide)) matched6).mpr h
  exact (by decide +kernel : checkAcross (pairs 4) ≠ true) pass
example : ∃ I : Set (Fin 6), Maximal (cycleGraph 6).IsIndepSet I ∧ 5 ∈ I ∧ 2 ∈ I ∧
    0 ∉ I ∧ 1 ∉ I ∧ 2 * I.ncard < Nat.card (Fin 6) :=
  small_of_missing matched6 (x := 0) (y := 1) (a := 5) (b := 2)
    (by decide) (by decide) (by decide) (by decide)

private lemma maximal_of_test {n : ℕ} (S : Finset (Fin n))
    (ind : ∀ a ∈ S, ∀ b ∈ S, ¬(cycleGraph n).Adj a b)
    (dom : ∀ x, x ∈ S ∨ ∃ y ∈ S, (cycleGraph n).Adj x y) :
    Maximal (cycleGraph n).IsIndepSet (S : Set (Fin n)) := by
  refine ⟨fun _ ha _ hb _ => ind _ ha _ hb, ?_⟩
  intro J hj sub x hx
  rcases dom x with m | ⟨y, hy, edge⟩
  · exact m
  · exact (hj hx (sub hy) edge.ne edge).elim

-- Two inclusion-maximal sets, not just two independent sets of different sizes.
example : Maximal (cycleGraph 6).IsIndepSet (↑({2, 5} : Finset (Fin 6)) : Set _) ∧
    Maximal (cycleGraph 6).IsIndepSet (↑({0, 2, 4} : Finset (Fin 6)) : Set _) :=
  ⟨maximal_of_test _ (by decide +kernel) (by decide +kernel),
    maximal_of_test _ (by decide +kernel) (by decide +kernel)⟩

-- K₂ is the corona of the one-vertex tree. An isolated vertex is also well-covered,
-- but it cannot meet the no-isolates hypothesis in the matching characterization.
example : Uniform (corona (⊥ : SimpleGraph Unit)) := corona_uniform _
example : Uniform (⊥ : SimpleGraph Unit) := by
  intro I J hi hj
  have topMax (S : Set Unit) (h : Maximal (⊥ : SimpleGraph Unit).IsIndepSet S) : S = Set.univ :=
    Set.eq_univ_iff_forall.mpr (fun _ =>
      h.2 (y := Set.univ) (fun _ _ _ _ _ => id) S.subset_univ trivial)
  rw [topMax I hi, topMax J hj]; exact ⟨Equiv.refl _⟩
example : ¬∃ M : (⊥ : SimpleGraph Unit).Subgraph, M.IsPerfectMatching := by
  rintro ⟨M, p⟩
  obtain ⟨v, e, _⟩ := Subgraph.isPerfectMatching_iff.mp p ()
  exact M.adj_sub e

-- The converse from well-coveredness to complete neighborhoods needs bipartiteness.
-- In K₄ every maximal independent set is a singleton, but a third vertex can neighbor
-- both ends of a matched edge and is not adjacent to itself.
private abbrev clique4 := (⊤ : SimpleGraph (Fin 4))
private def cliquePairs : clique4.Subgraph where
  verts := Set.univ
  Adj a b := a ≠ b ∧ a.val / 2 = b.val / 2
  adj_sub := And.left
  edge_vert := fun _ => trivial
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
private instance : DecidableRel cliquePairs.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
private lemma clique_single {I : Set (Fin 4)} (h : Maximal clique4.IsIndepSet I) :
    ∃ v, I = {v} := by
  have non : I.Nonempty := by
    by_contra! empty
    subst I
    have ind : clique4.IsIndepSet {(0 : Fin 4)} := by simp [SimpleGraph.IsIndepSet]
    exact (h.2 ind (Set.empty_subset _) (rfl : (0 : Fin 4) ∈ ({0} : Set (Fin 4))))
  obtain ⟨v, hv⟩ := non
  refine ⟨v, Set.Subset.antisymm (fun x hx => ?_) (Set.singleton_subset_iff.mpr hv)⟩
  by_contra ne
  exact h.1 hx hv ne ne
example : Uniform clique4 ∧ cliquePairs.IsPerfectMatching ∧ checkAcross cliquePairs = false := by
  refine ⟨?_, ?_, by decide +kernel⟩
  · intro I J hi hj
    obtain ⟨a, rfl⟩ := clique_single hi
    obtain ⟨b, rfl⟩ := clique_single hj
    exact ⟨Equiv.ofUnique _ _⟩
  · apply Subgraph.isPerfectMatching_iff.mpr
    unfold ExistsUnique
    decide +kernel

end WellCoveredBipartiteTest
