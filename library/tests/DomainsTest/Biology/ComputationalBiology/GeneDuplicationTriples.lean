/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.GeneDuplicationTriples

/-!
# Consequences of the gene-duplication triple theorem

`DomainsTest.Biology.ComputationalBiology.GeneDuplicationTriples.duplication_has_three_leaves` extracts three
pairwise distinct leaves from a duplication under an LCA reconciliation.
`DomainsTest.Biology.ComputationalBiology.GeneDuplicationTriples.lca_cost_independent` compares two LCA maps.
`DomainsTest.Biology.ComputationalBiology.GeneDuplicationTriples.strict_improvement_excludes_minimizer` excludes
minimizers when a competing species tree has fewer inconsistent vertices.
`DomainsTest.Biology.ComputationalBiology.GeneDuplicationTriples.cooptimal_species_have_equal_triple_cost`
shows that two minimizing species trees have the same triple-inconsistency cost.
`DomainsTest.Biology.ComputationalBiology.GeneDuplicationTriples.distinct_child_images_exclude_duplication` exercises the
child-image characterization, and
`DomainsTest.Biology.ComputationalBiology.GeneDuplicationTriples.triple_minimizer_is_duplication_minimizer`
exercises the reverse minimizer implication.
`DomainsTest.Biology.ComputationalBiology.GeneDuplicationTriples.conflicting_trees` constructs the gene tree
`((a,b),c)` and species tree `(a,(b,c))`, proves their LCA reconciliation, and checks
the root's duplication and triple inconsistency and both costs of one.
-/

namespace DomainsTest.Biology.ComputationalBiology.GeneDuplicationTriples

open WantedExt.Biology.ComputationalBiology.GeneDuplicationTriplesWanted
open WantedExt.Biology.ComputationalBiology.LCAReconciliationWanted

private theorem distinct_child_images_exclude_duplication {X : Type*} (G : GeneTree X)
    (S : SpeciesTree X) (M : G.V → S.V)
    (hM : IsLCAReconciliation G.tree S.tree (leafMap G S) M)
    (u : G.V) (hu : ¬ G.tree.IsLeaf u)
    (hne : ∀ c ∈ G.tree.children u, M u ≠ M c) : ¬ IsDup G.tree S.tree M u := by
  intro hd
  obtain ⟨c, hc, heq⟩ := ((geneDuplication_iff_tripleInconsistency S
    (fun _ : Unit => G)).1 G M hM u hu).1.mp hd
  exact hne c hc heq

private theorem triple_minimizer_is_duplication_minimizer {X ι : Type*} [Fintype ι]
    (Gs : ι → GeneTree X) (S : SpeciesTree X)
    (M : (i : ι) → (Gs i).V → S.V)
    (hM : ∀ i, IsLCAReconciliation (Gs i).tree S.tree (leafMap (Gs i) S) (M i))
    (hmin : ∀ T : SpeciesTree X, tripleInconsistencyCost Gs S ≤ tripleInconsistencyCost Gs T) :
    ∀ (T : SpeciesTree X) (N : (i : ι) → (Gs i).V → T.V),
      (∀ i, IsLCAReconciliation (Gs i).tree T.tree (leafMap (Gs i) T) (N i)) →
      duplicationCost Gs S M ≤ duplicationCost Gs T N := by
  exact ((geneDuplication_iff_tripleInconsistency S Gs).2.2 M hM).mpr hmin

private theorem duplication_has_three_leaves {X : Type*} (G : GeneTree X)
    (S : SpeciesTree X) (M : G.V → S.V)
    (hM : IsLCAReconciliation G.tree S.tree (leafMap G S) M)
    (u : G.V) (hd : IsDup G.tree S.tree M u) :
    ∃ x y z : {v : G.V // G.tree.IsLeaf v}, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  have ht := ((geneDuplication_iff_tripleInconsistency S (fun _ : Unit => G)).1
    G M hM u hd.1).2.mp hd
  obtain ⟨t, ⟨hx, hy, hz, hxy, hxz, hyz, _⟩, _⟩ := ht
  exact ⟨⟨t.x, hx⟩, ⟨t.y, hy⟩, ⟨t.z, hz⟩,
    fun h => hxy (congrArg Subtype.val h),
    fun h => hxz (congrArg Subtype.val h),
    fun h => hyz (congrArg Subtype.val h)⟩

private theorem lca_cost_independent {X ι : Type*} [Fintype ι]
    (Gs : ι → GeneTree X) (S : SpeciesTree X)
    (M N : (i : ι) → (Gs i).V → S.V)
    (hM : ∀ i, IsLCAReconciliation (Gs i).tree S.tree (leafMap (Gs i) S) (M i))
    (hN : ∀ i, IsLCAReconciliation (Gs i).tree S.tree (leafMap (Gs i) S) (N i)) :
    duplicationCost Gs S M = duplicationCost Gs S N := by
  have h := (geneDuplication_iff_tripleInconsistency S Gs).2.1
  exact (h M hM).trans (h N hN).symm

private theorem strict_improvement_excludes_minimizer {X ι : Type*} [Fintype ι]
    (Gs : ι → GeneTree X) (S S' : SpeciesTree X)
    (M : (i : ι) → (Gs i).V → S.V)
    (hM : ∀ i, IsLCAReconciliation (Gs i).tree S.tree (leafMap (Gs i) S) (M i))
    (hlt : tripleInconsistencyCost Gs S' < tripleInconsistencyCost Gs S) :
    ¬ ∀ (T : SpeciesTree X) (N : (i : ι) → (Gs i).V → T.V),
      (∀ i, IsLCAReconciliation (Gs i).tree T.tree (leafMap (Gs i) T) (N i)) →
      duplicationCost Gs S M ≤ duplicationCost Gs T N := by
  intro hmin
  have h := ((geneDuplication_iff_tripleInconsistency S Gs).2.2 M hM).mp hmin S'
  exact (not_lt_of_ge h) hlt

private theorem cooptimal_species_have_equal_triple_cost {X ι : Type*} [Fintype ι]
    (Gs : ι → GeneTree X) (S T : SpeciesTree X)
    (M : (i : ι) → (Gs i).V → S.V) (N : (i : ι) → (Gs i).V → T.V)
    (hM : ∀ i, IsLCAReconciliation (Gs i).tree S.tree (leafMap (Gs i) S) (M i))
    (hN : ∀ i, IsLCAReconciliation (Gs i).tree T.tree (leafMap (Gs i) T) (N i))
    (hminS : ∀ (T' : SpeciesTree X) (N' : (i : ι) → (Gs i).V → T'.V),
      (∀ i, IsLCAReconciliation (Gs i).tree T'.tree (leafMap (Gs i) T') (N' i)) →
      duplicationCost Gs S M ≤ duplicationCost Gs T' N')
    (hminT : ∀ (T' : SpeciesTree X) (N' : (i : ι) → (Gs i).V → T'.V),
      (∀ i, IsLCAReconciliation (Gs i).tree T'.tree (leafMap (Gs i) T') (N' i)) →
      duplicationCost Gs T N ≤ duplicationCost Gs T' N') :
    tripleInconsistencyCost Gs S = tripleInconsistencyCost Gs T := by
  exact le_antisymm
    (((geneDuplication_iff_tripleInconsistency S Gs).2.2 M hM).mp hminS T)
    (((geneDuplication_iff_tripleInconsistency T Gs).2.2 N hN).mp hminT S)

private def concreteParent (species : Bool) (v : Fin 5) : Option (Fin 5) :=
  if v = 4 then none else if v = 3 then some 4
  else if (if species then v = 0 else v = 2) then some 4 else some 3

private def concreteTree (species : Bool) : RootedBinTree (Fin 5) where
  parent := concreteParent species
  root := 4
  parent_root := by cases species <;> rfl
  parent_isSome := by cases species <;> decide
  reach_root := by
    intro v
    cases species <;> fin_cases v <;>
      first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
  binary := by
    intro u
    cases species <;> fin_cases u <;> simp [Fin.univ_succ, Finset.filter_insert, concreteParent]

private theorem concrete_children (species : Bool) (v : Fin 5) :
    (concreteTree species).children v =
      if v = 3 then (if species then {1, 2} else {0, 1})
      else if v = 4 then (if species then {0, 3} else {2, 3}) else ∅ :=
  by
    classical
    cases species <;> fin_cases v <;> ext c <;> fin_cases c <;>
      simp [RootedBinTree.children, concreteTree, concreteParent]

private theorem concrete_leaf (species : Bool) (v : Fin 5) :
    (concreteTree species).IsLeaf v ↔ v.val < 3 := by
  rw [RootedBinTree.IsLeaf, concrete_children]
  cases species <;> fin_cases v <;> simp

private def concreteLeaves (species : Bool) :
    Fin 3 ≃ {v : Fin 5 // (concreteTree species).IsLeaf v} where
  toFun x := ⟨⟨x.val, lt_trans x.isLt (by decide)⟩, (concrete_leaf species _).mpr x.isLt⟩
  invFun v := ⟨v.val.val, (concrete_leaf species _).mp v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private abbrev concreteGene : GeneTree (Fin 3) where
  V := Fin 5
  tree := concreteTree false
  label := (concreteLeaves false).symm.toEmbedding

private abbrev concreteSpecies : SpeciesTree (Fin 3) where
  V := Fin 5
  tree := concreteTree true
  leaf := concreteLeaves true

private def concreteMap (v : Fin 5) : Fin 5 := if v.val < 3 then v else 4

private theorem concrete_le (species : Bool) (v u : Fin 5) :
    (concreteTree species).Le v u ↔
      some v = some u ∨ concreteParent species v = some u ∨
        (concreteParent species v).bind (concreteParent species) = some u := by
  have hnone (v : Fin 5) : (concreteTree species).ancestor 3 v = none := by
    cases species <;> fin_cases v <;> rfl
  constructor
  · rintro ⟨k, hk⟩
    rcases k with _ | _ | _ | k
    · exact Or.inl hk
    · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inr hk)
    · have hn : (concreteTree species).ancestor (k + 3) v = none := by
        rw [RootedBinTree.ancestor, Function.iterate_add_apply]
        change Nat.iterate (fun o => o.bind (concreteParent species)) k
          ((concreteTree species).ancestor 3 v) = none
        rw [hnone]
        exact Function.iterate_fixed rfl k
      rw [hn] at hk
      cases hk
  · rintro (h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

private theorem concrete_lca :
    IsLCAReconciliation concreteGene.tree concreteSpecies.tree
      (leafMap concreteGene concreteSpecies) concreteMap := by
  constructor
  · intro v hv
    rw [leafMap, dite_eq_left hv]
    change (if v.val < 3 then v else 4) = v
    exact ite_eq_left ((concrete_leaf false v).mp hv)
  · intro u hu
    change ¬ (concreteTree false).IsLeaf u at hu
    change (∀ c ∈ (concreteTree false).children u,
      (concreteTree true).Le (concreteMap c) (concreteMap u)) ∧
      ∀ s, (∀ c ∈ (concreteTree false).children u,
        (concreteTree true).Le (concreteMap c) s) →
        (concreteTree true).Le (concreteMap u) s
    rw [concrete_leaf] at hu
    fin_cases u <;> simp_all [concrete_children, concrete_le, concreteMap, concreteParent]
    intro s
    fin_cases s <;> simp

private theorem concrete_duplication (v : Fin 5) :
    IsDup (concreteTree false) (concreteTree true) concreteMap v ↔ v = 4 := by
  by_cases hv : (concreteTree false).IsLeaf v
  · have hn : v ≠ 4 := by
      rw [concrete_leaf] at hv
      intro h
      subst v
      exact (by decide : ¬ (4 : Fin 5).val < 3) hv
    exact iff_of_false (fun h => h.1 hv) hn
  · rw [((geneDuplication_iff_tripleInconsistency concreteSpecies
        (fun _ : Unit => concreteGene)).1 concreteGene concreteMap concrete_lca v hv).1]
    change (∃ c ∈ (concreteTree false).children v, concreteMap v = concreteMap c) ↔ v = 4
    rw [concrete_children]
    fin_cases v <;> simp [concreteMap]

private theorem concrete_inconsistency (v : Fin 5) :
    IsTripleInconsistent concreteGene concreteSpecies v ↔ v = 4 := by
  by_cases hv : (concreteTree false).IsLeaf v
  · have hn : v ≠ 4 := by
      rw [concrete_leaf] at hv
      intro h
      subst v
      exact (by decide : ¬ (4 : Fin 5).val < 3) hv
    have hanc (x : Fin 5) (h : (concreteTree false).Le x v) : x = v := by
      rw [concrete_leaf] at hv
      rw [concrete_le] at h
      fin_cases v <;> fin_cases x <;> simp_all [concreteParent]
    apply iff_of_false _ hn
    rintro ⟨t, ⟨_, _, _, hxy, _, _, _, hx, hy, _⟩, _⟩
    exact hxy ((hanc t.x hx).trans (hanc t.y hy).symm)
  · exact ((geneDuplication_iff_tripleInconsistency concreteSpecies
      (fun _ : Unit => concreteGene)).1 concreteGene concreteMap concrete_lca v hv).2.symm.trans
        (concrete_duplication v)

private theorem conflicting_trees :
    IsLCAReconciliation concreteGene.tree concreteSpecies.tree
      (leafMap concreteGene concreteSpecies) concreteMap ∧
    IsDup concreteGene.tree concreteSpecies.tree concreteMap 4 ∧
    IsTripleInconsistent concreteGene concreteSpecies 4 ∧
    ¬ IsDup concreteGene.tree concreteSpecies.tree concreteMap 3 ∧
    ¬ IsTripleInconsistent concreteGene concreteSpecies 3 ∧
    duplicationCost (fun _ : Unit => concreteGene) concreteSpecies (fun _ => concreteMap) = 1 ∧
    tripleInconsistencyCost (fun _ : Unit => concreteGene) concreteSpecies = 1 := by
  classical
  refine ⟨concrete_lca, (concrete_duplication 4).mpr rfl,
    (concrete_inconsistency 4).mpr rfl, ?_, ?_, ?_, ?_⟩
  · exact fun h => (by decide : (3 : Fin 5) ≠ 4) ((concrete_duplication 3).mp h)
  · simp [concrete_inconsistency]
  · simp [duplicationCost, gd, dupIndicator, concrete_duplication]
  · simp [tripleInconsistencyCost, concrete_inconsistency]
    have h : (Finset.univ.filter fun x : Fin 5 => x = 4) = {4} := by
      ext x
      simp
    rw [h]
    rfl

end DomainsTest.Biology.ComputationalBiology.GeneDuplicationTriples
