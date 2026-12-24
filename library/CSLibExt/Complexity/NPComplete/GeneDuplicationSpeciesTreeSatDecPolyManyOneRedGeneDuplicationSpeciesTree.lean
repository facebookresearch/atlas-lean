/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GeneDuplicationSpeciesTreeDefs
import CSLibExt.Bioinformatics.Phylogenetics.Splits
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.SubsetSumCorrect
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to gene duplication

The theorem `satDec_polyManyOneRed_geneDuplicationSpeciesTree` reduces SAT through vertex cover.
Each graph vertex contributes one three-leaf gene tree and each edge contributes two. A gene
tree costs one duplication exactly when the species tree fails to display its rooted triplet.
The missed triplets yield a vertex cover. Conversely, a cover gives a nested family of clusters
that extends to a binary species tree within the duplication budget.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GeneDuplicationSpeciesTree

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount (IsBinaryHierarchy)
open Cslib.Bioinformatics.Phylogenetics.Splits (DisplaysTriplet
  exists_isBinaryHierarchy_superset)

private abbrev root : Finset ℕ := {0, 1, 2}
private abbrev cherry : Finset ℕ := {0, 1}
private abbrev branchLists : List (List ℕ) := [[0, 1, 2], [0, 1], [0], [1], [2]]
private abbrev branchSets : Finset (Finset ℕ) := {root, cherry, {0}, {1}, {2}}

private def arcGene (e : ℕ × ℕ) : GeneTree := ([0, e.1, e.2], branchLists)

private def singleGene (a : ℕ) : GeneTree := ([a], [[0]])

private theorem arc_clusters (e : ℕ × ℕ) : geneClusters (arcGene e) = branchSets := by
  change geneClusters (arcGene (0, 0)) = branchSets
  decide +kernel

private theorem single_clusters (a : ℕ) : geneClusters (singleGene a) = {{0}} := by
  change geneClusters (singleGene 0) = {{0}}
  decide +kernel

private theorem branch_hierarchy : IsBinaryHierarchy (Finset.range 3) branchSets := by
  unfold IsBinaryHierarchy
  decide +kernel

private theorem single_hierarchy :
    IsBinaryHierarchy (Finset.range 1) ({{0}} : Finset (Finset ℕ)) := by
  unfold IsBinaryHierarchy
  decide +kernel

private theorem branch_indices : ∀ c ∈ branchLists, ∀ x ∈ c, x < 3 := by decide +kernel

private theorem arc_labels (e : ℕ × ℕ) :
    species (arcGene e) root = {0, e.1, e.2} ∧
    species (arcGene e) cherry = {0, e.1} ∧
    species (arcGene e) {0} = {0} ∧
    species (arcGene e) {1} = {e.1} ∧
    species (arcGene e) {2} = {e.2} := by
  simp only [species, Finset.image_insert, Finset.image_singleton]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem branch_children :
    ∀ C ∈ branchSets, ∀ D ∈ branchSets,
      (D ⊂ C ∧ (∀ E ∈ branchSets, D ⊂ E → ¬ E ⊂ C)) ↔
      (C = root ∧ (D = cherry ∨ D = {2})) ∨
      (C = cherry ∧ (D = {0} ∨ D = {1})) := by decide +kernel

private theorem single_cost (S : Finset (Finset ℕ)) (a : ℕ) :
    duplications S (singleGene a) = 0 := by
  classical
  rw [duplications, single_clusters, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro C hc hd
  obtain ⟨D, hm, hlt, _⟩ := hd
  rw [single_clusters] at hm
  exact hlt.ne ((Finset.mem_singleton.mp hm).trans (Finset.mem_singleton.mp hc).symm)

private abbrev Displays (S : Finset (Finset ℕ)) (e : ℕ × ℕ) := DisplaysTriplet S ⟨0, e.1, e.2⟩

open Classical in
private theorem arc_cost {U : Finset ℕ} {S : Finset (Finset ℕ)} (hS : IsBinaryHierarchy U S)
    {e : ℕ × ℕ} (h0 : 0 ∈ U) (hu : e.1 ∈ U) (hv : e.2 ∈ U)
    (hu0 : e.1 ≠ 0) (hv0 : e.2 ≠ 0) :
    duplications S (arcGene e) = if Displays S e then 0 else 1 := by
  classical
  obtain ⟨hr, hp, hzero, hone, htwo⟩ := arc_labels e
  have onlyRoot {C : Finset ℕ} (hc : C ∈ branchSets)
      (h : IsDuplication S (arcGene e) C) : C = root := by
    obtain ⟨D, hm, hlt, hmax, himp⟩ := h
    rw [arc_clusters] at hm hmax
    rcases (branch_children C hc D hm).mp ⟨hlt, hmax⟩ with h | ⟨rfl, rfl | rfl⟩
    · exact h.1
    · exfalso
      have h := himp {0} (hS.2.2.1 _ h0) (by simp [hzero])
      rw [hp] at h
      exact hu0 (Finset.mem_singleton.mp (h (by simp)))
    · exfalso
      have h := himp {e.1} (hS.2.2.1 _ hu) (by simp [hone])
      rw [hp] at h
      exact hu0 (Finset.mem_singleton.mp (h (by simp))).symm
  have rootMem : root ∈ branchSets := by decide +kernel
  have cherryMem : cherry ∈ branchSets := by decide +kernel
  have rootDup : IsDuplication S (arcGene e) root ↔ ¬ Displays S e := by
    constructor
    · rintro ⟨D, hm, hlt, hmax, himp⟩ ⟨E, he, hE0, hEu, hEv⟩
      rw [arc_clusters] at hm hmax
      have hchild := (branch_children root rootMem D hm).mp ⟨hlt, hmax⟩
      rcases hchild with ⟨_, rfl | rfl⟩ | ⟨heq, _⟩
      · apply hEv
        refine himp E he ?_ (by rw [hr]; simp)
        rw [hp, Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨hE0, hEu⟩
      · have h := himp {e.2} (hS.2.2.1 _ hv) (by simp [htwo])
        rw [hr] at h
        exact hv0 (Finset.mem_singleton.mp (h (by simp))).symm
      · exact (by decide +kernel : root ≠ cherry) heq
    · intro h
      obtain ⟨hlt, hmax⟩ := (branch_children root rootMem cherry cherryMem).mpr
        (.inl ⟨rfl, .inl rfl⟩)
      refine ⟨cherry, by rwa [arc_clusters], hlt, by rwa [arc_clusters], ?_⟩
      intro E he hsub
      rw [hp] at hsub
      have h0' : 0 ∈ E := hsub (by simp)
      have hu' : e.1 ∈ E := hsub (by simp)
      have hv' : e.2 ∈ E := by
        by_contra hn
        exact h ⟨E, he, h0', hu', hn⟩
      rw [hr, Finset.insert_subset_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨h0', hu', hv'⟩
  have hf : branchSets.filter (IsDuplication S (arcGene e)) =
      if Displays S e then ∅ else {root} := by
    ext C
    by_cases hd : Displays S e
    · simp only [hd, ite_true, Finset.notMem_empty, iff_false]
      intro hc
      obtain ⟨hm, hi⟩ := Finset.mem_filter.mp hc
      have hC := onlyRoot hm hi
      subst C
      exact (rootDup.mp hi) hd
    · simp only [hd, ite_false, Finset.mem_singleton]
      exact ⟨fun hc => onlyRoot (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2,
        fun h => h ▸ Finset.mem_filter.mpr ⟨rootMem, rootDup.mpr hd⟩⟩
  rw [duplications, arc_clusters, hf]
  split <;> simp

private def gate (i : ℕ) : ℕ × ℕ := (2 * (i + 1), 2 * (i + 1) + 1)

private abbrev inlet (i : ℕ) := (gate i).1

private abbrev outlet (i : ℕ) := (gate i).2

private def wires (e : ℕ × ℕ) : List (ℕ × ℕ) :=
  [e, e.swap].map fun p => (outlet p.1, inlet p.2)

private def arcs (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range n).reverse.map gate ++ es.flatMap wires

private def instanceOf (n : ℕ) (es : List (ℕ × ℕ)) (k : ℕ) : GeneDuplicationSpeciesTreeInstance :=
  (2 * (n + 1), singleGene 0 :: singleGene 1 :: (arcs n es).map arcGene, k)

private theorem gate_mem {i n : ℕ} (hi : i < n) (es : List (ℕ × ℕ)) : gate i ∈ arcs n es :=
  List.mem_append_left _ (List.mem_map.mpr ⟨i, by simp [hi], rfl⟩)

private theorem wire_mem {e : ℕ × ℕ} {es : List (ℕ × ℕ)} (h : e ∈ es) {p : ℕ × ℕ}
    (hp : p ∈ wires e) (n : ℕ) : p ∈ arcs n es :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, h, hp⟩)

private theorem arc_bounds {n : ℕ} {es : List (ℕ × ℕ)}
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {p : ℕ × ℕ} (hp : p ∈ arcs n es) :
    (0 < p.1 ∧ p.1 < 2 * (n + 1)) ∧ (0 < p.2 ∧ p.2 < 2 * (n + 1)) := by
  rcases List.mem_append.mp hp with hg | hw
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    simp at hi
    dsimp [gate, inlet, outlet]
    omega
  · obtain ⟨e, hm, hp⟩ := List.mem_flatMap.mp hw
    obtain ⟨hu, hv⟩ := he e hm
    rcases (by simpa [wires] using hp :
        p = (outlet e.1, inlet e.2) ∨ p = (outlet e.2, inlet e.1)) with rfl | rfl <;>
      dsimp [inlet, outlet, gate] <;> omega

private theorem instance_wellFormed {n : ℕ} {es : List (ℕ × ℕ)} (k : ℕ)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n) : WellFormed (instanceOf n es k) := by
  refine ⟨by simp [instanceOf], ?_, ?_⟩
  · intro a ha
    change a < 2 * (n + 1) at ha
    rcases a with _ | _ | a
    · exact ⟨singleGene 0, by simp [instanceOf], by simp [singleGene]⟩
    · exact ⟨singleGene 1, by simp [instanceOf], by simp [singleGene]⟩
    · let i := a / 2
      have hi : i < n := by dsimp [i]; omega
      refine ⟨arcGene (gate i), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_map_of_mem (gate_mem hi es))), ?_⟩
      have h : a + 1 + 1 = inlet i ∨ a + 1 + 1 = outlet i := by
        dsimp [i, inlet, outlet, gate]
        omega
      rcases h with h | h
      · simp [arcGene, h]
      · simp [arcGene, h]
  · intro G hG
    have hs (a : ℕ) (ha : a < 2 * (n + 1)) :
        (∀ s ∈ (singleGene a).1, s < 2 * (n + 1)) ∧
        (∀ c ∈ (singleGene a).2, ∀ x ∈ c, x < (singleGene a).1.length) ∧
        IsBinaryHierarchy (Finset.range (singleGene a).1.length) (geneClusters (singleGene a)) :=
      ⟨by simpa [singleGene] using ha, by simp [singleGene],
        by rw [single_clusters]; exact single_hierarchy⟩
    simp only [instanceOf, List.mem_cons, List.mem_map] at hG
    rcases hG with rfl | rfl | ⟨e, he', rfl⟩
    · exact hs 0 (by omega)
    · exact hs 1 (by omega)
    · obtain ⟨hu, hv⟩ := arc_bounds he he'
      exact ⟨by simp [instanceOf, arcGene, hu.2, hv.2], branch_indices,
        by rw [arc_clusters]; exact branch_hierarchy⟩

open Classical in
private noncomputable def missed (S : Finset (Finset ℕ)) (as : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  as.filter fun e => decide (¬ Displays S e)

private theorem tally {n : ℕ} {es : List (ℕ × ℕ)} (k : ℕ)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    {S : Finset (Finset ℕ)} (hS : IsBinaryHierarchy (Finset.range (2 * (n + 1))) S) :
    ((instanceOf n es k).2.1.map (duplications S)).sum = (missed S (arcs n es)).length := by
  classical
  have hh : ∀ e ∈ arcs n es, duplications S (arcGene e) = if Displays S e then 0 else 1 := by
    intro e hm
    obtain ⟨hu, hv⟩ := arc_bounds he hm
    exact arc_cost hS (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr hu.2)
      (Finset.mem_range.mpr hv.2) hu.1.ne' hv.1.ne'
  simp only [instanceOf, List.map_cons, List.sum_cons, single_cost, zero_add, List.map_map]
  generalize arcs n es = as at hh ⊢
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hh
    rcases hh with ⟨ha, hs⟩
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, ha, ih hs, missed]
    by_cases hd : Displays S a <;> simp [hd, Nat.add_comm]

private def excluded (S : Finset (Finset ℕ)) (a : ℕ) : Finset (Finset ℕ) :=
  S.filter fun C => 0 ∈ C ∧ a ∉ C

private theorem display_lt {U : Finset ℕ} {S : Finset (Finset ℕ)} (hS : IsBinaryHierarchy U S)
    {e : ℕ × ℕ} (h : Displays S e) : (excluded S e.1).card < (excluded S e.2).card := by
  obtain ⟨C, hc, h0, hu, hv⟩ := h
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro D hd
    obtain ⟨hdS, hd0, hdu⟩ := Finset.mem_filter.mp hd
    refine Finset.mem_filter.mpr ⟨hdS, hd0, fun hdv => ?_⟩
    rcases hS.2.2.2.1 C hc D hdS with hs | hs | hs
    · exact hdu (hs hu)
    · exact hv (hs hdv)
    · exact Finset.disjoint_left.mp hs h0 hd0
  · intro heq
    have hm : C ∈ excluded S e.2 := Finset.mem_filter.mpr ⟨hc, h0, hv⟩
    exact (Finset.mem_filter.mp (heq.symm ▸ hm : C ∈ excluded S e.1)).2.2 hu

private def vertexOf (a : ℕ) := a / 2 - 1

private theorem vertex_inlet (i : ℕ) : vertexOf (inlet i) = i := by
  unfold vertexOf inlet gate
  omega

private theorem vertex_outlet (i : ℕ) : vertexOf (outlet i) = i := by
  unfold vertexOf outlet gate
  omega

private theorem cover_of_tree {n : ℕ} {es : List (ℕ × ℕ)} {k : ℕ}
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (h : GeneDuplicationSpeciesTreeFeasible (instanceOf n es k)) :
    ∃ A : Finset ℕ, A ⊆ Finset.range n ∧ A.card ≤ k ∧ ∀ e ∈ es, e.1 ∈ A ∨ e.2 ∈ A := by
  classical
  obtain ⟨S, hS, hcost⟩ := h
  rw [tally k he hS] at hcost
  let bad := missed S (arcs n es)
  let A := (bad.toFinset.image fun e => vertexOf e.1) ∩ Finset.range n
  refine ⟨A, Finset.inter_subset_right, ?_, ?_⟩
  · exact (Finset.card_le_card Finset.inter_subset_left).trans
      (Finset.card_image_le.trans ((List.toFinset_card_le _).trans hcost))
  · intro e hm
    obtain ⟨hu, hv⟩ := he e hm
    by_contra! hnone
    have forward {p : ℕ × ℕ} (hp : p ∈ arcs n es) (hb : vertexOf p.1 < n)
        (hn : vertexOf p.1 ∉ A) : (excluded S p.1).card < (excluded S p.2).card := by
      apply display_lt hS
      by_contra hd
      apply hn
      exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr
        ⟨p, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hp, decide_eq_true hd⟩), rfl⟩,
        Finset.mem_range.mpr hb⟩
    have hgate (i : ℕ) (hi : i < n) (hn : i ∉ A) :
        (excluded S (inlet i)).card < (excluded S (outlet i)).card :=
      forward (gate_mem hi es) (by simpa only [vertex_inlet] using hi)
        (by simpa only [vertex_inlet] using hn)
    have hlink (i j : ℕ) (hi : i < n) (hn : i ∉ A)
        (hw : (outlet i, inlet j) ∈ wires e) :
        (excluded S (outlet i)).card < (excluded S (inlet j)).card :=
      forward (wire_mem hm hw n) (by simpa only [vertex_outlet] using hi)
        (by simpa only [vertex_outlet] using hn)
    exact (hgate _ hu hnone.1).not_ge ((hlink _ _ hv hnone.2 (by simp [wires])).le.trans'
      ((hgate _ hv hnone.2).le.trans' (hlink _ _ hu hnone.1 (by simp [wires])).le))

private def level (A : Finset ℕ) (a : ℕ) : ℕ :=
  if a % 2 = 0 then (if vertexOf a ∈ A then 3 else 1)
  else (if vertexOf a ∈ A then 0 else 2)

private theorem level_inlet (A : Finset ℕ) (i : ℕ) :
    level A (inlet i) = if i ∈ A then 3 else 1 := by
  have h : inlet i % 2 = 0 := by unfold inlet gate; omega
  simp [level, h, vertex_inlet]

private theorem level_outlet (A : Finset ℕ) (i : ℕ) :
    level A (outlet i) = if i ∈ A then 0 else 2 := by
  have h : outlet i % 2 ≠ 0 := by unfold outlet gate; omega
  simp [level, h, vertex_outlet]

private theorem tree_of_cover {n : ℕ} {es : List (ℕ × ℕ)} {k : ℕ}
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (A : Finset ℕ) (hA : A.card ≤ k)
    (hc : ∀ e ∈ es, e.1 ∈ A ∨ e.2 ∈ A) :
    GeneDuplicationSpeciesTreeFeasible (instanceOf n es k) := by
  classical
  let U := Finset.range (2 * (n + 1))
  let part := fun j => U.filter fun a => a = 0 ∨ level A a ≤ j
  have h0 : 0 ∈ U := Finset.mem_range.mpr (by omega)
  let family := (Finset.range 4).image part
  obtain ⟨S, hS, hsub⟩ := exists_isBinaryHierarchy_superset (F := family) ⟨0, h0⟩
    (by rintro _ hm; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hm
        exact ⟨⟨0, Finset.mem_filter.mpr ⟨h0, Or.inl rfl⟩⟩, Finset.filter_subset _ _⟩)
    (by
      intro C hC D hD
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hC
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hD
      have mono : Monotone part := fun _ _ h _ hx =>
        Finset.mem_filter.mpr ((Finset.mem_filter.mp hx).imp_right
          (fun hh => hh.imp_right fun ha => ha.trans h))
      exact (le_total i j).imp (fun h => mono h) (fun h => Or.inl (mono h)))
  have good {p : ℕ × ℕ} (hp : p ∈ arcs n es) (hlt : level A p.1 < level A p.2) :
      Displays S p := by
    obtain ⟨hu, hv⟩ := arc_bounds he hp
    have hl : level A p.1 < 4 := by unfold level; split <;> split <;> omega
    refine ⟨part (level A p.1), hsub (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hl)),
      Finset.mem_filter.mpr ⟨h0, Or.inl rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu.2, Or.inr le_rfl⟩, ?_⟩
    exact fun h => (Finset.mem_filter.mp h).2.elim hv.1.ne' (Nat.not_le_of_lt hlt)
  let bs := (List.range n).reverse.map gate
  let ls := es.flatMap wires
  have hl : missed S ls = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp
    obtain ⟨e, hm, hw⟩ := List.mem_flatMap.mp hp
    have hg (i j : ℕ) (hij : i ∈ A ∨ j ∈ A) :
        level A (outlet i) < level A (inlet j) := by
      rw [level_outlet, level_inlet]
      rcases hij with hi | hj
      · simp only [hi, ite_true]; split <;> decide
      · simp only [hj, ite_true]; split <;> decide
    have hlt : level A p.1 < level A p.2 := by
      rcases (by simpa [wires] using hw :
          p = (outlet e.1, inlet e.2) ∨ p = (outlet e.2, inlet e.1)) with rfl | rfl
      · exact hg _ _ (hc e hm)
      · exact hg _ _ (hc e hm).symm
    simp [good (List.mem_append_right _ hp) hlt]
  refine ⟨S, hS, ?_⟩
  rw [tally k he hS]
  change (missed S (bs ++ ls)).length ≤ k
  rw [missed, List.filter_append, ← missed, ← missed, hl, List.append_nil]
  have hnd : (missed S bs).Nodup :=
    ((List.nodup_reverse.mpr List.nodup_range).map (fun i j h => by
      have hh := congrArg (fun a : ℕ × ℕ => vertexOf a.1) h
      simpa only [vertex_inlet] using hh)).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  apply (Finset.card_le_card (t := A.image gate) ?_).trans (Finset.card_image_le.trans hA)
  intro p hp
  obtain ⟨hp', hbad⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp'
  have hi' : i < n := by simpa using hi
  refine Finset.mem_image.mpr ⟨i, ?_, rfl⟩
  by_contra h
  have hlt : level A (inlet i) < level A (outlet i) := by simp [level_inlet, level_outlet, h]
  exact (of_decide_eq_true hbad) (good (gate_mem hi' es) hlt)

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect (edgesOfBits cliqueToDensest)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst)

private theorem marked_mem {ps : List (ℕ × ℕ)} {bs : List Bool} {e : ℕ × ℕ} :
    e ∈ markedEdges ps bs ↔ (e, true) ∈ ps.zip bs := by
  simp only [markedEdges, List.mem_filterMap]
  constructor
  · rintro ⟨⟨p, b⟩, hp, h⟩
    cases b <;> simp_all
  · intro h
    exact ⟨(e, true), h, rfl⟩

private theorem edge_bounds {n : ℕ} {bs : List Bool} :
    ∀ e ∈ edgesOfBits n bs, e.1 < n ∧ e.2 < n := by
  intro e he
  obtain ⟨h, h'⟩ := mem_pairs.mp (List.of_mem_zip (marked_mem.mp he)).1
  exact ⟨h.trans h', h'⟩

private theorem cover_iff {n : ℕ} {bs : List Bool} {s : Finset (Fin n)} {A : Finset ℕ}
    (hb : bs.length = (pairs n).length) (hA : ∀ i : Fin n, i ∈ s ↔ i.val ∈ A) :
    (toGraph n bs).IsVertexCover (s : Set (Fin n)) ↔
      ∀ e ∈ edgesOfBits n bs, e.1 ∈ A ∨ e.2 ∈ A := by
  rw [isVertexCover_toGraph_iff hb hA]
  have hget (q : ℕ) (hq : q < (pairs n).length) :
      bs.getD q false = bs[q]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  constructor
  · intro h e he
    obtain ⟨q, hq, heq⟩ := List.mem_iff_getElem.mp (marked_mem.mp he)
    simp only [List.length_zip, hb, min_self] at hq
    simp only [List.getElem_zip, Prod.mk.injEq] at heq
    simpa only [heq.1] using h q hq ((hget q hq).trans heq.2)
  · intro h q hq ht
    apply h _ (marked_mem.mpr ?_)
    have hz : q < ((pairs n).zip bs).length := by simpa [List.length_zip, hb] using hq
    refine List.mem_iff_getElem.mpr ⟨q, hz, ?_⟩
    rw [List.getElem_zip]
    exact Prod.ext rfl ((hget q hq).symm.trans ht)

private theorem decision_instance {n k : ℕ} {bs : List Bool}
    (hb : bs.length = (pairs n).length) (hk : k ≤ n) :
    vertexCoverDec (encodeKG k n bs) =
      geneDuplicationSpeciesTreeDec (bitEncode (instanceOf n (edgesOfBits n bs) k)) := by
  classical
  rw [Bool.eq_iff_iff, vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right hb]
  simp only [geneDuplicationSpeciesTreeDec, bitDecode_bitEncode, decide_eq_true_eq,
    and_iff_right (instance_wellFormed k edge_bounds)]
  constructor
  · rintro ⟨s, rfl, hc⟩
    exact tree_of_cover edge_bounds (s.image Fin.val) Finset.card_image_le
      ((cover_iff hb (fun i => by simp [Fin.val_inj])).mp hc)
  · intro h
    obtain ⟨A, _, hcard, hcov⟩ := cover_of_tree edge_bounds h
    let s := Finset.univ.filter (fun i : Fin n => i.val ∈ A)
    have hmem (i : Fin n) : i ∈ s ↔ i.val ∈ A := by simp [s]
    have himage : s.image Fin.val ⊆ A := by
      rintro _ hm
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
      exact (hmem i).mp hi
    have hs : s.card ≤ k := by
      rw [← Finset.card_image_of_injective s Fin.val_injective]
      exact (Finset.card_le_card himage).trans hcard
    obtain ⟨t, hst, _, ht⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ s) hs
      (by simpa using hk)
    refine ⟨t, ht, ?_⟩
    intro u v huv
    exact (((cover_iff hb hmem).mpr hcov) huv).imp (@hst _) (@hst _)

/-! ### Encoding the reduction -/

private theorem encode_nil {α : Type*} [BitstringEncoding α] :
    bitEncode ([] : List α) = [] := rfl

-- The two scans emit the two unary headers and then the enlarged adjacency matrix.
private def headerBit : Fin 3 → Bool → Fin 3 × Bits
  | 0, b => (if b then 0 else 1, [b])
  | 1, true => (1, [true])
  | 1, false => (2, [true, false])
  | _, _ => (2, [])

private def matrixBit : Fin 3 → Bool → Fin 3 × Bits
  | 0, b => (if b then 0 else 1, [])
  | 1, true => (1, [true])
  | 1, false => (2, [])
  | _, b => (2, [b])

private def addRow (x : Bits) : Bits :=
  scan headerBit (fun _ => []) 0 x ++ scan matrixBit (fun _ => []) 0 x

private theorem poly_addRow : IsPolyTime addRow :=
  polyAppend (polyScan headerBit _ 0) (polyScan matrixBit _ 0)

private theorem addRow_code (k n : ℕ) (bs : Bits) :
    addRow (encodeKG k n bs) = encodeKG k (n + 1) (List.replicate n true ++ bs) := by
  have finished (xs : Bits) :
      scan headerBit (fun _ => []) 2 xs = [] ∧ scan matrixBit (fun _ => []) 2 xs = xs := by
    induction xs with
    | nil => exact ⟨rfl, rfl⟩
    | cons x xs ih => exact ⟨ih.1, congrArg (x :: ·) ih.2⟩
  have row (n : ℕ) :
      scan headerBit (fun _ => []) 1 (List.replicate n true ++ false :: bs) =
        List.replicate (n + 1) true ++ [false] ∧
      scan matrixBit (fun _ => []) 1 (List.replicate n true ++ false :: bs) =
        List.replicate n true ++ bs := by
    induction n with
    | zero => simp [scan, headerBit, matrixBit, (finished bs).1, (finished bs).2]
    | succ n ih =>
      exact ⟨congrArg (true :: ·) ih.1, congrArg (true :: ·) ih.2⟩
  unfold addRow encodeKG
  induction k with
  | zero =>
    change (false :: scan headerBit (fun _ => []) 1 (List.replicate n true ++ false :: bs)) ++
      scan matrixBit (fun _ => []) 1 (List.replicate n true ++ false :: bs) = _
    simp [(row n).1, (row n).2, List.append_assoc]
  | succ k ih => exact congrArg (true :: ·) ih

private def rowArcs (p : ℕ × ℕ) : List (ℕ × ℕ) :=
  if p.1 = 0 then [gate (p.2 - 1)] else wires (p.1 - 1, p.2 - 1)

private theorem rowArcs_code (n : ℕ) (bs : Bits) :
    (edgesOfBits (n + 1) (List.replicate n true ++ bs)).flatMap rowArcs =
      arcs n (edgesOfBits n bs) := by
  let row := (List.range n).reverse.map (fun j => (0, j + 1))
  have hlen : row.length = n := by simp [row]
  have firstRow : markedEdges row (List.replicate n true) = row := by
    rw [← hlen]
    generalize row = ps
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      change p :: markedEdges ps (List.replicate ps.length true) = p :: ps
      rw [ih]
  have shift (ps : List (ℕ × ℕ)) (ws : Bits) :
      markedEdges (ps.map fun p => (p.1 + 1, p.2 + 1)) ws =
        (markedEdges ps ws).map (fun p => (p.1 + 1, p.2 + 1)) := by
    induction ps generalizing ws with
    | nil => rfl
    | cons p ps ih =>
      cases ws with
      | nil => rfl
      | cons b bs =>
        cases b
        · exact ih bs
        · exact congrArg ((p.1 + 1, p.2 + 1) :: ·) (ih bs)
  rw [edgesOfBits, KGVerify.pairs_succ]
  change (markedEdges (row ++ _) (List.replicate n true ++ bs)).flatMap rowArcs = _
  have splitRow : markedEdges (row ++ (pairs n).map (fun p => (p.1 + 1, p.2 + 1)))
      (List.replicate n true ++ bs) =
      row ++ (edgesOfBits n bs).map (fun p => (p.1 + 1, p.2 + 1)) := by
    unfold markedEdges
    rw [List.zip_append (by simp [hlen]), List.filterMap_append]
    change markedEdges row _ ++ markedEdges _ _ = _
    rw [firstRow, shift, edgesOfBits]
  have hrow : row.flatMap rowArcs = (List.range n).reverse.map gate := by
    dsimp only [row]
    rw [List.flatMap_map]
    change ((List.range n).reverse.flatMap fun j => [gate j]) = _
    rw [← List.map_eq_flatMap]
  have unshift (p : ℕ × ℕ) : rowArcs (p.1 + 1, p.2 + 1) = wires p := by
    cases p
    rfl
  simp only [splitRow, List.flatMap_append, hrow, arcs, List.flatMap_map, unshift]

-- Each emitted gene is one list element. The variable bits are its two species labels.
private def geneFrame (a b : Bits) : Bits :=
  delimit (delimit (delimit [] ++ delimit a ++ delimit b) ++ bitEncode branchLists)

private def genesForEndpoints (a b : Bits) : Bits :=
  if a.isEmpty then geneFrame (false :: b) (true :: b)
  else geneFrame (true :: a) (false :: b) ++ geneFrame (true :: b) (false :: a)

private def emitGenes (s : Bits) := genesForEndpoints (firstFrame s) (afterFrame s)

private theorem poly_emitGenes : IsPolyTime emitGenes := by
  have prepend (d : Bool) {f : Bits → Bits} (hf : IsPolyTime f) :
      IsPolyTime (fun x => d :: f x) := polyAppend (polyConst [d]) hf
  have frame {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
      IsPolyTime (fun x => geneFrame (a x) (b x)) :=
    (polyPack (polyAppend (polyConst (delimit []))
      (polyAppend (ha.comp polyDelimit) (hb.comp polyDelimit)))
      (polyConst (bitEncode branchLists))).comp polyDelimit
  exact polyIte (polyFirstFrame.comp polyIsEmpty)
    (frame (prepend false polyAfterFrame) (prepend true polyAfterFrame))
    (polyAppend (frame (prepend true polyFirstFrame) (prepend false polyAfterFrame))
      (frame (prepend true polyAfterFrame) (prepend false polyFirstFrame)))

private theorem emitGenes_code (e : ℕ × ℕ) (he : 0 < e.2) :
    emitGenes (bitEncode e) = bitEncode ((rowArcs e).map arcGene) := by
  obtain ⟨a, b⟩ := e
  have g (u v : ℕ) :
      geneFrame (encodeNat u) (encodeNat v) = delimit (bitEncode (arcGene (u, v))) := by
    change geneFrame (encodeNat u) (encodeNat v) =
      delimit (delimit (bitEncode ([0, u, v] : List ℕ)) ++ bitEncode branchLists)
    simp only [geneFrame, bitEncode_cons, BinaryNatEncoding.bitEncode_nat, List.append_assoc,
      encode_nil, List.append_nil, show encodeNat 0 = [] from rfl]
  change 0 < b at he
  change emitGenes (delimit (encodeNat a) ++ encodeNat b) = _
  rw [emitGenes, firstFrame_delimit, afterFrame_delimit, genesForEndpoints]
  cases a with
  | zero =>
    have hzero : (encodeNat 0).isEmpty = true := rfl
    rw [ite_eq_left hzero, ← Emit3.encodeNat_bit0 b he, ← Emit3.encodeNat_bit1 b, g]
    simp [rowArcs, gate, Nat.sub_add_cancel he, bitEncode_cons,
      encode_nil]
  | succ a =>
    have ha : encodeNat (a + 1) ≠ [] := by simp [Emit3.encodeNat_eq_nil]
    rw [ite_eq_right (by simpa [List.isEmpty_iff] using ha), ← Emit3.encodeNat_bit1 (a + 1),
      ← Emit3.encodeNat_bit0 b he, ← Emit3.encodeNat_bit1 b,
      ← Emit3.encodeNat_bit0 (a + 1) (Nat.succ_pos _), g, g]
    simp [rowArcs, wires, inlet, outlet, gate, Nat.sub_add_cancel he, bitEncode_cons,
      encode_nil]

-- The input padding pays for the duplicated labels in the output of each iteration.
private def padded (r : Bits) : Bits := delimit (delimit (delimit r))

private def advance (s : Bits) : Bits :=
  let edges := firstFrame^[3] s
  if edges.isEmpty then s else
    padded (afterFrame edges) ++ (afterFrame s ++ emitGenes (firstFrame edges))

private theorem poly_padded : IsPolyTime padded :=
  polyDelimit.comp (polyDelimit.comp polyDelimit)

private theorem poly_advance : IsPolyTime advance := by
  have edges : IsPolyTime (firstFrame^[3]) :=
    (polyFirstFrame.comp polyFirstFrame).comp polyFirstFrame
  have write := (edges.comp polyFirstFrame).comp poly_emitGenes
  have keep : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  apply polyIte (edges.comp polyIsEmpty) keep
  exact polyAppend ((edges.comp polyAfterFrame).comp poly_padded) (polyAppend polyAfterFrame write)

private theorem emitGenes_length (s : Bits) :
    (emitGenes s).length ≤ 16 * s.length + 64 + 4 * (bitEncode branchLists).length := by
  have h := length_frames s
  unfold emitGenes genesForEndpoints
  split <;>
    simp only [geneFrame, List.length_append, length_delimit, List.length_cons, List.length_nil] <;>
    omega

private theorem advance_length (s : Bits) :
    (advance s).length ≤ s.length + (71 + 4 * (bitEncode branchLists).length) := by
  have h : 8 * (firstFrame^[3] s).length + (afterFrame s).length ≤ s.length := by
    have h₁ := length_frames s
    have h₂ := length_frames (firstFrame s)
    have h₃ := length_frames (firstFrame (firstFrame s))
    change 8 * (firstFrame (firstFrame (firstFrame s))).length + _ ≤ _
    omega
  have hp := length_frames (firstFrame^[3] s)
  have hg := emitGenes_length (firstFrame (firstFrame^[3] s))
  unfold advance
  dsimp only
  split
  · exact Nat.le_add_right _ _
  · simp only [padded, length_delimit, List.length_append]
    omega

private def translate (x : Bits) : Bits :=
  afterFrame (advance^[(bitEncode (padded x)).length + 1] (padded x))

private theorem poly_translate : IsPolyTime translate := by
  have growth (s : Bits) : (bitEncode (advance s)).length ≤
      (bitEncode s).length + 3 * (71 + 4 * (bitEncode branchLists).length) := by
    simp only [length_bitEncode_bits]
    have bound := advance_length s
    omega
  exact poly_padded.comp ((poly_advance.iterate _ growth).comp polyAfterFrame)

private theorem read_padded (r acc : Bits) : firstFrame^[3] (padded r ++ acc) = r := by
  have peel (x : Bits) : firstFrame (delimit x) = x := by
    simpa only [List.append_nil] using firstFrame_delimit x []
  change firstFrame (firstFrame (firstFrame (delimit (delimit (delimit r)) ++ acc))) = r
  rw [firstFrame_delimit, peel, peel]

private theorem advance_frames (ps : List (ℕ × ℕ)) (acc : Bits) :
    advance (padded (bitEncode ps) ++ acc) =
      match ps with
      | [] => padded [] ++ acc
      | p :: rest => padded (bitEncode rest) ++ (acc ++ emitGenes (bitEncode p)) := by
  unfold advance
  simp only [read_padded]
  cases ps with
  | nil => simp [padded, encode_nil]
  | cons p ps => simp [padded, bitEncode_cons, List.isEmpty_iff, SSVerify.delimit_ne_nil]

private theorem translate_code (ps : List (ℕ × ℕ)) (hp : ∀ p ∈ ps, 0 < p.2) :
    translate (bitEncode ps) = bitEncode ((ps.flatMap rowArcs).map arcGene) := by
  have join (xs ys : List GeneTree) : bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
    simp only [bitEncode_eq_flatMap, List.flatMap_append]
  have run (ps : List (ℕ × ℕ)) (hp : ∀ p ∈ ps, 0 < p.2) (t : ℕ) (ht : ps.length ≤ t) (acc : Bits) :
      advance^[t] (padded (bitEncode ps) ++ acc) =
        padded [] ++ (acc ++ bitEncode ((ps.flatMap rowArcs).map arcGene)) := by
    induction ps generalizing t acc with
    | nil =>
      simpa only [List.flatMap_nil, List.map_nil, encode_nil, List.append_nil] using
        Function.iterate_fixed (advance_frames [] acc) t
    | cons p ps ih =>
      cases t with
      | zero => simp at ht
      | succ t =>
        rw [Function.iterate_succ_apply, advance_frames, ih (fun e he => hp e (by simp [he]))
          _ (by simpa using ht), emitGenes_code p (hp _ (by simp)), List.flatMap_cons,
          List.map_append, join, List.append_assoc]
  have hz : ps.length ≤ (bitEncode ps).length := by
    clear hp run
    induction ps with
    | nil => simp
    | cons p ps ih =>
      rw [bitEncode_cons, List.length_append, length_delimit, List.length_cons]
      omega
  have ht : ps.length ≤ (bitEncode (padded (bitEncode ps))).length + 1 := by
    simp only [length_bitEncode_bits, padded, length_delimit]
    omega
  unfold translate
  have hr := run ps hp _ ht []
  rw [List.append_nil, List.nil_append] at hr
  rw [hr]
  exact afterFrame_delimit _ _

private def encodeFields (vertices edges bound : Bits) : Bits :=
  if decide (decodeNat bound < decodeNat vertices) then
    delimit (false :: vertices) ++
      (delimit (bitEncode [singleGene 0, singleGene 1] ++ translate edges) ++ bound)
  else []

private def packInstance (s : Bits) : Bits :=
  encodeFields (firstFrame s) (firstFrame (afterFrame s)) (firstFrame (afterFrame (afterFrame s)))

private theorem poly_packInstance : IsPolyTime packInstance := by
  have hk := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have he := (polyAfterFrame.comp polyFirstFrame).comp poly_translate
  exact polyIte (polyNatLt hk polyFirstFrame)
    (polyPack (polyAppend (polyConst [false]) polyFirstFrame)
      (polyPack (polyAppend (polyConst (bitEncode [singleGene 0, singleGene 1])) he) hk))
    (polyConst [])

private def reduce : Bits → Bits := packInstance ∘ cliqueToDensest ∘ addRow

private theorem poly_reduce : IsPolyTime reduce :=
  (poly_addRow.comp CliqueReduction.isPolyTime_cliqueToDensest).comp poly_packInstance

private theorem decision_empty : geneDuplicationSpeciesTreeDec [] = false := rfl

private theorem reduce_code (k n : ℕ) (bs : Bits) :
    vertexCoverDec (encodeKG k n bs) =
      geneDuplicationSpeciesTreeDec (reduce (encodeKG k n bs)) := by
  simp only [reduce, Function.comp_apply, addRow_code, cliqueToDensest, decodeKG_encodeKG,
    List.length_append, List.length_replicate, length_pairs_succ]
  by_cases hb : bs.length = (pairs n).length
  · rw [ite_eq_left (by omega)]
    let ps := edgesOfBits (n + 1) (List.replicate n true ++ bs)
    change _ = geneDuplicationSpeciesTreeDec (packInstance (delimit (encodeNat (n + 1)) ++
      (delimit (bitEncode ps) ++ (delimit (encodeNat k) ++ encodeNat (k.choose 2)))))
    simp only [packInstance, encodeFields, firstFrame_delimit, afterFrame_delimit, decode_encodeNat,
      decide_eq_true_eq]
    by_cases hk : k ≤ n
    · rw [ite_eq_left (Nat.lt_succ_of_le hk)]
      have hp : ∀ e ∈ ps, 0 < e.2 := fun e he =>
        Nat.zero_lt_of_lt (mem_pairs.mp (List.of_mem_zip (marked_mem.mp he)).1).1
      rw [translate_code ps hp, rowArcs_code, ← Emit3.encodeNat_bit0 (n + 1) (Nat.succ_pos _)]
      have encoded : bitEncode (instanceOf n (edgesOfBits n bs) k) =
          delimit (encodeNat (2 * (n + 1))) ++
            (delimit (bitEncode [singleGene 0, singleGene 1] ++
              bitEncode ((arcs n (edgesOfBits n bs)).map arcGene)) ++ encodeNat k) := by
        change delimit (encodeNat (2 * (n + 1))) ++
          (delimit (bitEncode (singleGene 0 :: singleGene 1 ::
            (arcs n (edgesOfBits n bs)).map arcGene)) ++ encodeNat k) = _
        simp only [bitEncode_cons, encode_nil, List.append_nil, List.append_assoc]
      rw [← encoded]
      exact decision_instance hb hk
    · rw [ite_eq_right (by omega), decision_empty, Bool.eq_false_iff, ne_eq, vertexCoverDec,
        kgDec_encodeKG_eq_true]
      rintro ⟨_, s, rfl, _⟩
      exact hk (by simpa using Finset.card_le_univ s)
  · rw [ite_eq_right (by omega), show packInstance [] = [] from rfl, decision_empty,
      Bool.eq_false_iff, ne_eq, vertexCoverDec, kgDec_encodeKG_eq_true]
    exact fun h => hb h.1

/-- **SAT reduces to GENE DUPLICATION (species tree inference).** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Ma, Li, and Zhang (2000); Bansal, Eulenstein, and Wehe
(2009), Sections 1-2. -/
public theorem satDec_polyManyOneRed_geneDuplicationSpeciesTree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec geneDuplicationSpeciesTreeDec := by
  refine ⟨reduce ∘ isToVc ∘ flipKG ∘ reduceClique, isPolyTime_reduceClique.comp
    (isPolyTime_flipKG.comp (isPolyTime_isToVc.comp poly_reduce)), fun x => ?_⟩
  simp only [Function.comp_apply, satDec_eq_cliqueDec_reduceClique, cliqueDec_eq_indSetDec_flipKG,
    indSetDec_eq_vertexCoverDec_isToVc]
  unfold isToVc
  split
  · split <;> exact reduce_code _ _ _
  · exact reduce_code 1 0 []

end MetaMathlibExt.Complexity.NPComplete.GeneDuplicationSpeciesTree
