/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.NJMerge

/-!
# Tests for NJMerge on nearly additive input

The quartet tree `01|23` with unit branch lengths, exact distances and one singleton constraint
per taxon satisfies every hypothesis of `returns_trueTree`. From the initial state NJMerge
reaches a completed run, and every completed run forms the cherry `{0, 1}` (or its complement)
and never the non-split `{0, 2}`. Under the hypotheses of `returns_trueTree`, including
agreement of the constraints, two completed runs form the same splits.
-/

namespace DomainsTest.Biology.Phylogenetics.NJMerge

open Finset Cslib.Bioinformatics.Phylogenetics.NeighborJoining WantedExt.Biology.NJMergeWanted

/-! ### The quartet tree -/

/-- The edges of the quartet tree: taxa `0, 1` hang from `4`, taxa `2, 3` from `5`. -/
def quartetAdj (u v : ℕ) : Bool :=
  (u == 0 && v == 4) || (u == 4 && v == 0) || (u == 1 && v == 4) || (u == 4 && v == 1) ||
    (u == 2 && v == 5) || (u == 5 && v == 2) || (u == 3 && v == 5) || (u == 5 && v == 3) ||
    (u == 4 && v == 5) || (u == 5 && v == 4)

/-- The quartet tree `01|23` on six vertices. -/
def quartet : SimpleGraph (Fin 6) where
  Adj u v := quartetAdj u.val v.val = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel quartet.Adj := fun u v =>
  inferInstanceAs (Decidable (quartetAdj u.val v.val = true))

theorem quartet_adj_0_4 : quartet.Adj 0 4 := by decide

theorem quartet_adj_4_5 : quartet.Adj 4 5 := by decide

/-- The only edges between internal vertices are `{4, 5}`, in both orientations. -/
theorem quartet_internal : ∀ a b : Fin 6, quartet.Adj a b → 4 ≤ a.val → 4 ≤ b.val →
    (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 4) := by
  decide

/-- The taxa `0, 1, 2, 3` sit at the vertices with the same numbers. -/
def leaf (x : Fin 4) : Fin 6 := ⟨x.val, by omega⟩

/-- A vertex coloring constant across the edges of `H` is constant on reachable pairs. -/
theorem eq_of_reachable {V : Type*} {H : SimpleGraph V} (f : V → Bool)
    (hf : ∀ u v, H.Adj u v → f u = f v) {u v : V} (h : H.Reachable u v) : f u = f v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (hf _ _ hadj).trans ih

/-- After deleting the internal edge, `{0, 1, 4}` is cut off from `{2, 3, 5}`. -/
theorem quartet_cut {u v : Fin 6}
    (h : (quartet.deleteEdges {s(4, 5)}).Reachable u v) :
    decide (u.val < 2 ∨ u.val = 4) = decide (v.val < 2 ∨ v.val = 4) := by
  refine eq_of_reachable (fun u => decide (u.val < 2 ∨ u.val = 4)) ?_ h
  intro u v huv
  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at huv
  revert u v
  decide

theorem quartet_degree (v : Fin 6) :
    quartet.degree v = if v.val < 4 then 1 else 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  revert v
  decide

theorem quartet_isTree : quartet.IsTree := by
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨?_, ?_⟩
  · have h4 : ∀ u, quartet.Reachable u 4 := by
      have a04 : quartet.Adj 0 4 := quartet_adj_0_4
      have a14 : quartet.Adj 1 4 := by decide
      have a25 : quartet.Adj 2 5 := by decide
      have a35 : quartet.Adj 3 5 := by decide
      have a54 : quartet.Adj 5 4 := quartet_adj_4_5.symm
      intro u
      fin_cases u
      · exact a04.reachable
      · exact a14.reachable
      · exact a25.reachable.trans a54.reachable
      · exact a35.reachable.trans a54.reachable
      · exact .refl _
      · exact a54.reachable
    exact ⟨fun u v => (h4 u).trans (h4 v).symm⟩
  · have hsum := quartet.sum_degrees_eq_twice_card_edges
    have h10 : ∑ v : Fin 6, (if v.val < 4 then 1 else 3) = 10 := by decide
    simp only [quartet_degree, h10] at hsum
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card,
      Fintype.card_fin]
    omega

theorem quartet_isBinary : IsBinaryPhylogeneticTree quartet leaf := by
  refine ⟨quartet_isTree, fun x y h => Fin.ext (by simpa [leaf] using congrArg Fin.val h),
    fun v => ?_, fun v hv => ?_⟩
  · rw [quartet_degree]
    constructor
    · intro h
      have hv : v.val < 4 := by
        by_contra hv
        rw [ite_eq_right hv] at h
        omega
      exact ⟨⟨v.val, hv⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      simp [leaf]
  · rw [quartet_degree, ite_eq_right]
    intro h
    exact hv ⟨⟨v.val, h⟩, rfl⟩

/-- The tree metric of the quartet with unit branch lengths. -/
noncomputable def quartetDist (x y : Fin 4) : ℝ := quartet.dist (leaf x) (leaf y)

theorem quartetDist_eq (x y : Fin 4) (p : quartet.Walk (leaf x) (leaf y)) (hp : p.IsPath) :
    quartetDist x y = (p.edges.map fun _ => (1 : ℝ)).sum := by
  obtain ⟨q, hq, hql⟩ :=
    (quartet_isTree.connected.preconnected (leaf x) (leaf y)).exists_path_of_dist
  have hpq : (⟨p, hp⟩ : quartet.Path (leaf x) (leaf y)) = ⟨q, hq⟩ :=
    (SimpleGraph.isAcyclic_iff_subsingleton_path.mp quartet_isTree.isAcyclic _ _).elim _ _
  have : p = q := congrArg Subtype.val hpq
  subst this
  simp [quartetDist, ← hql]

/-- One singleton constraint per taxon. -/
def singletons (i : Fin 4) : Constraint (Fin 4) := ({i}, ∅)

/-- The quartet instance satisfies every hypothesis of `returns_trueTree`; this records the
conclusion for it. -/
theorem quartet_returns :
    ∀ t, Run quartetDist singletons t →
      (∃ u, Relation.ReflTransGen Step t u ∧ u.clusters.card ≤ 3) ∧
      (t.clusters.card ≤ 3 → ∀ A : Finset (Fin 4),
        (A ∈ t.formed ∨ univ \ A ∈ t.formed) ↔
          ∃ a b, quartet.Adj a b ∧ a ∉ Set.range leaf ∧ b ∉ Set.range leaf ∧
            ∀ x, x ∈ A ↔ (quartet.deleteEdges {s(a, b)}).Reachable (leaf x) a) :=
  returns_trueTree quartet leaf quartet_isBinary (fun _ => 1) (fun _ _ => one_pos)
    quartetDist quartetDist quartetDist_eq 1 (fun _ _ => le_rfl)
    ⟨s(0, 4), (SimpleGraph.mem_edgeSet quartet).mpr quartet_adj_0_4, rfl⟩
    (fun x y => by simp [quartetDist, SimpleGraph.dist_comm])
    (fun x => by simp [quartetDist]) (fun x y => by norm_num) 4 singletons
    (fun i => ⟨singleton_nonempty i, by
      unfold IsBinaryConstraint
      exact Or.inl ⟨(card_singleton i).le, rfl⟩⟩)
    (fun i j hij => disjoint_singleton.mpr hij) (fun x => ⟨x, mem_singleton_self x⟩)
    (fun i A => by
      simp only [singletons, notMem_empty, false_iff, not_exists, not_and]
      intro a b _ hA hne hAi
      exact hAi ((hne.subset_singleton_iff).mp (hA ▸ inter_subset_right)))

/-! ### Both conclusions on the quartet -/

/-- The first conclusion at the initial state: NJMerge completes on the quartet. -/
theorem quartet_completes :
    ∃ u, Run quartetDist singletons u ∧ u.clusters.card ≤ 3 := by
  obtain ⟨u, hu, h3⟩ := (quartet_returns _ .refl).1
  exact ⟨u, hu, h3⟩

/-- No taxon is a vertex outside `{0, 1, 2, 3}`. -/
theorem notMem_range_leaf {v : Fin 6} (hv : 4 ≤ v.val) : v ∉ Set.range leaf := by
  rintro ⟨x, rfl⟩
  have := x.isLt
  simp only [leaf] at hv
  omega

/-- The second conclusion, "if" direction: every completed run forms `{0, 1}` or its
complement. -/
theorem quartet_forms_cherry (u : State (Fin 4) 4) (hu : Run quartetDist singletons u)
    (h3 : u.clusters.card ≤ 3) : {0, 1} ∈ u.formed ∨ univ \ {0, 1} ∈ u.formed := by
  refine ((quartet_returns u hu).2 h3 {0, 1}).mpr ⟨4, 5, quartet_adj_4_5,
    notMem_range_leaf (by decide), notMem_range_leaf (by decide), fun x => ?_⟩
  constructor
  · intro hx
    refine SimpleGraph.Adj.reachable ?_
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    fin_cases x <;> simp_all <;> decide
  · intro h
    have := quartet_cut h
    fin_cases x <;> simp_all [leaf]

/-- The second conclusion, "only if" direction: no completed run forms `{0, 2}`. -/
theorem quartet_not_forms (u : State (Fin 4) 4) (hu : Run quartetDist singletons u)
    (h3 : u.clusters.card ≤ 3) : {0, 2} ∉ u.formed := by
  intro hmem
  obtain ⟨a, b, hab, ha, hb, hA⟩ := ((quartet_returns u hu).2 h3 {0, 2}).mp (Or.inl hmem)
  have hint : ∀ v : Fin 6, v ∉ Set.range leaf → 4 ≤ v.val := by
    intro v hv
    by_contra h
    exact hv ⟨⟨v.val, by omega⟩, rfl⟩
  rcases quartet_internal a b hab (hint a ha) (hint b hb) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h2 := quartet_cut ((hA 2).mp (by simp))
    simp [leaf] at h2
  · have h0 := (hA 0).mp (by simp)
    rw [Sym2.eq_swap] at h0
    have := quartet_cut h0
    simp [leaf] at this

/-! ### Ties do not matter -/

/-- Under the hypotheses of `returns_trueTree`, including near-additivity and agreement of
the constraints, any two completed NJMerge runs form the same splits. -/
theorem formed_iff_formed {X V : Type*} [Fintype X] [DecidableEq X]
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (ι : X → V)
    (hT : IsBinaryPhylogeneticTree G ι) (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) (d D : X → X → ℝ)
    (hd : ∀ x y (p : G.Walk (ι x) (ι y)), p.IsPath → d x y = (p.edges.map w).sum)
    (μ : ℝ) (hμ : ∀ e ∈ G.edgeSet, μ ≤ w e) (hmin : ∃ e ∈ G.edgeSet, w e = μ)
    (hDsymm : ∀ x y, D x y = D y x) (hD0 : ∀ x, D x x = 0)
    (hDd : ∀ x y, |D x y - d x y| < μ / 2)
    (k : ℕ) (T : Fin k → Constraint X)
    (hconstraints : ∀ i, (T i).1.Nonempty ∧ IsBinaryConstraint (T i))
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (T i).1 (T j).1)
    (hcover : ∀ x, ∃ i, x ∈ (T i).1)
    (hagrees : ∀ i A, A ∈ (T i).2 ↔ ∃ a b, G.Adj a b ∧
      A = side G ι a b ∩ (T i).1 ∧ A.Nonempty ∧ A ≠ (T i).1)
    (t u : State X k) (ht : Run D T t) (hu : Run D T u) (ht3 : t.clusters.card ≤ 3)
    (hu3 : u.clusters.card ≤ 3) (A : Finset X) :
    (A ∈ t.formed ∨ univ \ A ∈ t.formed) ↔ (A ∈ u.formed ∨ univ \ A ∈ u.formed) := by
  have h := returns_trueTree G ι hT w hw d D hd μ hμ hmin hDsymm hD0 hDd k T hconstraints
    hdisjoint hcover hagrees
  exact ((h t ht).2 ht3 A).trans ((h u hu).2 hu3 A).symm

end DomainsTest.Biology.Phylogenetics.NJMerge
