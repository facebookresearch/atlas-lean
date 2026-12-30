/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graph.GraphMinor
public import MathlibExt.Combinatorics.SimpleGraph.MatchingCutGirth
import MathlibExt.Combinatorics.Graph.MinorBranchSets
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Positivity

/-!
# Mader's exponential average-degree bound for a complete minor

Contract edges with few common neighbours. When no such edge remains, a neighbourhood is dense
enough for the induction hypothesis, and its central vertex supplies the last branch set.
-/

public section

namespace MetaMathlibExt

open SimpleGraph
open MathlibExt.Combinatorics.MatchingCutGirthWanted (avgDegree)

attribute [local instance] FinGraph.fin

-- Adjoin the centre of the neighbourhood as a singleton branch.
private theorem lift_neighborhood_minor {G : FinGraph.{0}} (a : G.V) {r : ℕ}
    (h : IsMinor (cliqueFinGraph r) ⟨G.G.neighborSet a, G.G.induce (G.G.neighborSet a)⟩) :
    IsMinor (cliqueFinGraph (r + 1)) G := by
  let S := G.G.neighborSet a
  obtain ⟨B, hB⟩ := (isMinor_iff_exists_branchSetModel _ _).mp h
  let D (i : Fin r) : Set G.V := Subtype.val '' B i
  have hc (i : Fin r) : (G.G.induce (D i)).Connected := by
    let f : ((G.G.induce S).induce (B i)) →g G.G.induce (D i) :=
      ⟨Set.imageFactorization Subtype.val (B i), fun e ↦ e⟩
    exact (hB.connected i).map f Set.imageFactorization_surjective
  have havoid (i : Fin r) : a ∉ D i := by
    rintro ⟨x, _, hx⟩
    exact (G.G.ne_of_adj x.property) hx.symm
  let C : Fin (r + 1) → Set G.V := Fin.cases {a} D
  apply (isMinor_iff_exists_branchSetModel _ _).mpr
  refine ⟨C, ⟨Fin.cases (show (G.G.induce {a}).Connected from Connected.of_subsingleton) hc,
    ?_, ?_⟩⟩
  · intro i j
    induction i using Fin.cases <;> induction j using Fin.cases
    · exact fun hn ↦ (hn rfl).elim
    · exact fun _ ↦ Set.disjoint_singleton_left.mpr (havoid _)
    · exact fun _ ↦ Set.disjoint_singleton_right.mpr (havoid _)
    · intro hn
      apply Set.disjoint_left.mpr
      rintro z ⟨x, hx, rfl⟩ ⟨y, hy, h⟩
      exact Set.disjoint_left.mp (hB.disjoint (fun he ↦ hn (congrArg Fin.succ he))) hx
        (Subtype.ext h ▸ hy)
  · intro i j hij
    have hne := cliqueFinGraph_adj.mp hij
    induction i using Fin.cases <;> induction j using Fin.cases
    · exact (hne rfl).elim
    · rename_i j
      obtain ⟨y, hy⟩ := (hB.connected j).nonempty
      exact ⟨a, rfl, y, ⟨y, hy, rfl⟩, y.property⟩
    · rename_i i
      obtain ⟨x, hx⟩ := (hB.connected i).nonempty
      exact ⟨x, ⟨x, hx, rfl⟩, a, rfl, x.property.symm⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := hB.edge
        (cliqueFinGraph_adj.mpr (fun he ↦ hne (congrArg Fin.succ he)))
      exact ⟨x, ⟨x, hx, rfl⟩, y, ⟨y, hy, rfl⟩, hxy⟩

-- Contract ab by keeping a and removing b. The only edges lost are ab and the duplicates
-- at their common neighbours; the lower bound suffices for the density argument.
/-- Contracting an edge in a finite graph gives a nonempty minor on one fewer vertex,
losing at most one edge plus the number of common neighbours of the endpoints. -/
theorem exists_minor_contractEdge_card_bound (G : FinGraph.{0}) {a b : G.V} (hab : G.G.Adj a b) :
    ∃ J : FinGraph.{0}, IsMinor J G ∧ Nat.card J.V + 1 = Nat.card G.V ∧
      0 < Nat.card J.V ∧ Nat.card G.G.edgeSet ≤ Nat.card J.G.edgeSet +
        Nat.card (G.G.commonNeighbors a b) + 1 := by
  classical
  let _ := Fintype.ofFinite G.V
  let S : Set G.V := ({b} : Set G.V)ᶜ
  let a' : S := ⟨a, hab.ne⟩
  let f (x : G.V) : S := if hx : x = b then a' else ⟨x, hx⟩
  let L := G.G.induce S
  let J := G.G.map f
  have hfix (z : S) : f z = z := by
    have hz : (z : G.V) ≠ b := z.property
    simp [f, hz]
  have hnot (z : G.V) (hz : z ≠ b) : (f z : G.V) = z := by simp [f, hz]
  have hfb : f b = a' := by simp [f]
  have hfa : f a = a' := hfix a'
  have hminor : IsMinor ⟨S, J⟩ G := by
    refine .of_step (.contractEdge _ _ f (fun z ↦ ⟨z, hfix z⟩) a b hab hab.ne (hfa.trans hfb.symm)
      ?_ ?_)
    · intro i j hij
      have he := congrArg Subtype.val hij
      by_cases hi : i = b <;> by_cases hj : j = b <;> simp [f, hi, hj, a'] at he <;> grind only
    · intro i j
      rw [show J = G.G.map f from rfl, map_adj']
      grind
  have hn := Fintype.card_compl_set ({b} : Set G.V)
  rw [Set.card_singleton] at hn
  have hV : Nonempty G.V := ⟨a⟩
  have hS : Nonempty S := ⟨a'⟩
  refine ⟨⟨S, J⟩, hminor, ?_, Nat.card_pos, ?_⟩
  · change Nat.card S + 1 = Nat.card G.V
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    change Fintype.card (↑({b} : Set G.V)ᶜ) + 1 = _
    rw [hn]
    have := Fintype.card_pos (α := G.V)
    omega
  -- Keep the edges not incident with b; the exclusive neighbours of b give distinct new edges.
  have hL : L ≤ J := by
    intro x y hxy
    have hne := (induce_adj.mp hxy).ne
    have hh := map_adj_apply' (f := f) (induce_adj.mp hxy) (show f x ≠ f y by
      rw [hfix, hfix]; exact Subtype.coe_ne_coe.mp hne)
    rwa [hfix, hfix] at hh
  let A := G.G.neighborFinset a
  let B := G.G.neighborFinset b
  let T := (B \ A).erase a
  let e (z : G.V) : Sym2 S := s(a', f z)
  have hT {z} (hz : z ∈ T) : z ≠ a ∧ G.G.Adj b z ∧ ¬G.G.Adj a z := by
    simpa [T, A, B] using hz
  have hnew : T.image e ⊆ J.edgeFinset \ L.edgeFinset := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hza, hbz, hnaz⟩ := hT hz
    have hfz := hnot z hbz.ne.symm
    have hne : f b ≠ f z := by rw [hfb]; intro he; exact hza (hfz ▸ congrArg Subtype.val he.symm)
    apply Finset.mem_sdiff.mpr
    constructor
    · apply mem_edgeFinset.mpr
      change J.Adj a' (f z)
      rw [← hfb]
      exact map_adj_apply' hbz hne
    · intro he
      have hh : G.G.Adj a (f z) := mem_edgeFinset.mp he
      exact hnaz (hfz ▸ hh)
  have hinj : Set.InjOn e T := by
    intro z hz w hw heq
    have hh := congrArg Subtype.val (Sym2.congr_right.mp heq)
    rwa [hnot z (hT hz).2.1.ne.symm, hnot w (hT hw).2.1.ne.symm] at hh
  have hbound := Finset.card_le_card hnew
  rw [Finset.card_image_of_injOn hinj, Finset.card_sdiff_of_subset (edgeFinset_mono hL)] at hbound
  have hdiff := Finset.card_sdiff_add_card_inter B A
  have ha : a ∈ B \ A := by simp [A, B, hab.symm]
  have herase := Finset.card_erase_add_one ha
  have hdel : L.edgeFinset.card + G.G.degree b = G.G.edgeFinset.card := by
    dsimp only [L, S]
    rw [card_edgeFinset_induce_compl_singleton, card_edgeFinset_deleteIncidenceSet,
      Nat.sub_add_cancel (G.G.degree_le_card_edgeFinset b)]
  have hinter : (B ∩ A).card = Nat.card (G.G.commonNeighbors a b) := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card (G.G.commonNeighbors a b)]
    congr 1
    ext z
    simp [A, B, mem_commonNeighbors, and_comm]
  have hret := Finset.card_le_card (edgeFinset_mono hL)
  change Nat.card G.G.edgeSet ≤ Nat.card J.edgeSet + _ + 1
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, ← edgeFinset_card]
  change ((B \ A).erase a).card ≤ _ at hbound
  have hbcard : B.card = G.G.degree b := card_neighborFinset_eq_degree ..
  omega

private theorem exists_adj_of_card_edges_pos (G : FinGraph) (h : 0 < Nat.card G.G.edgeSet) :
    ∃ a b, G.G.Adj a b := by
  apply ne_bot_iff_exists_adj.mp
  intro he
  simp [he] at h

private theorem empty_minor (G : FinGraph.{0}) : IsMinor (cliqueFinGraph 0) G := by
  apply (isMinor_iff_exists_branchSetModel _ _).mpr
  exact ⟨fun i ↦ i.elim0, ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun {i} ↦ i.elim0⟩⟩

private theorem singleton_minor (G : FinGraph.{0}) (a : G.V) : IsMinor (cliqueFinGraph 1) G :=
  lift_neighborhood_minor a (empty_minor _)

-- The degree of a neighbour inside the neighbourhood counts their common neighbours.
private theorem neighborhood_dense (G : FinGraph.{0}) (a : G.V) (c : ℕ)
    (h : ∀ b, G.G.Adj a b → c ≤ Nat.card (G.G.commonNeighbors a b)) :
    c * Nat.card (G.G.neighborSet a) ≤ 2 * Nat.card (G.G.induce (G.G.neighborSet a)).edgeSet := by
  classical
  let _ := Fintype.ofFinite G.V
  let S := G.G.neighborSet a
  let L := G.G.induce S
  have hd (b : S) : c ≤ L.degree b := by
    have hm := congrArg Finset.card (G.G.map_neighborFinset_induce (s := S) b)
    rw [Finset.card_map, card_neighborFinset_eq_degree] at hm
    refine (h b b.property).trans ?_
    rw [show L.degree b = _ from hm, Nat.card_eq_fintype_card,
      ← Set.toFinset_card (G.G.commonNeighbors a b)]
    apply Finset.card_le_card
    intro z hz
    have hp := (G.G.mem_commonNeighbors).mp (Set.mem_toFinset.mp hz)
    exact Finset.mem_inter.mpr ⟨(G.G.mem_neighborFinset _ _).mpr hp.2, Set.mem_toFinset.mpr hp.1⟩
  change c * Nat.card S ≤ 2 * Nat.card L.edgeSet
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card,
    ← L.sum_degrees_eq_twice_card_edges]
  simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun b _ ↦ hd b)

private theorem dense_step (k : ℕ) (ih : ∀ L : FinGraph.{0}, 0 < Nat.card L.V →
    2 ^ k * Nat.card L.V ≤ 2 * Nat.card L.G.edgeSet → IsMinor (cliqueFinGraph (k + 2)) L)
    (G : FinGraph.{0}) (hn : 0 < Nat.card G.V) (hd : 2 ^ k * Nat.card G.V ≤ Nat.card G.G.edgeSet) :
    IsMinor (cliqueFinGraph (k + 3)) G := by
  by_cases h : ∃ a b, G.G.Adj a b ∧ Nat.card (G.G.commonNeighbors a b) < 2 ^ k
  · obtain ⟨a, b, hab, hsmall⟩ := h
    obtain ⟨J, hJG, hcard, hpos, hcount⟩ :=
      exists_minor_contractEdge_card_bound G hab
    have hden : 2 ^ k * Nat.card J.V ≤ Nat.card J.G.edgeSet := by
      rw [← hcard, Nat.mul_add, Nat.mul_one] at hd
      omega
    exact (dense_step k ih J hpos hden).trans hJG
  · -- Every edge now has at least 2^k common neighbours.
    have hp : 0 < 2 ^ k * Nat.card G.V := Nat.mul_pos (by positivity) hn
    obtain ⟨a, b, hab⟩ := exists_adj_of_card_edges_pos G (hp.trans_le hd)
    have : Nonempty (G.G.neighborSet a) := ⟨⟨b, hab⟩⟩
    apply lift_neighborhood_minor a
    exact ih _ Nat.card_pos (neighborhood_dense G a _ (fun b hb ↦
      le_of_not_gt fun hh ↦ h ⟨a, b, hb, hh⟩))
termination_by Nat.card G.V
decreasing_by omega

private theorem clique_minor_of_edge_bound (k : ℕ) (G : FinGraph.{0}) (hn : 0 < Nat.card G.V)
    (hd : 2 ^ k * Nat.card G.V ≤ 2 * Nat.card G.G.edgeSet) :
    IsMinor (cliqueFinGraph (k + 2)) G := by
  induction k generalizing G with
  | zero =>
    simp only [pow_zero, one_mul] at hd
    obtain ⟨a, b, hab⟩ := exists_adj_of_card_edges_pos G (by omega)
    exact lift_neighborhood_minor a (singleton_minor _ ⟨b, hab⟩)
  | succ k ih =>
    apply dense_step k ih G hn
    rw [pow_succ, Nat.mul_right_comm] at hd
    omega

/-- **Exponential average degree forces a complete minor.** For every natural number $r$, every
finite simple graph $G$ of average degree at least $2^{r-2}$ contains $K_r$ as a minor.

Source: Reinhard Diestel, *Graph Theory*, 6th ed., Proposition 7.2.1, p. 185
(Chapter 7) (not read; unverified). -/
theorem mader_cliqueMinor_of_averageDegree {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ) (hd : (2 : ℚ) ^ ((r : ℤ) - 2) ≤ avgDegree G) :
    IsMinor (cliqueFinGraph r) ⟨V, G⟩ := by
  have hp : 0 < avgDegree G := (zpow_pos (by decide : (0 : ℚ) < 2) _).trans_le hd
  have hn : 0 < Fintype.card V := by
    by_contra! hh
    have hz := Nat.eq_zero_of_le_zero hh
    simp [avgDegree, hz] at hp
  match r with
  | 0 => exact empty_minor _
  | 1 => exact singleton_minor _ (Fintype.card_pos_iff.mp hn).some
  | k + 2 =>
    have he : (2 : ℚ) ^ k * Fintype.card V ≤ 2 * G.edgeFinset.card := by
      apply (le_div_iff₀ (by exact_mod_cast hn)).mp
      simpa [Nat.cast_add, avgDegree] using hd
    apply clique_minor_of_edge_bound k _ (Nat.card_eq_fintype_card.trans_gt hn)
    change 2 ^ k * Nat.card V ≤ 2 * Nat.card G.edgeSet
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card]
    exact_mod_cast he

end MetaMathlibExt
