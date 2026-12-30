/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BranchwidthMemNP
import CSLibExt.Bioinformatics.Phylogenetics.TreeBridge
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.BinaryCspEmit
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import MathlibExt.Combinatorics.SimpleGraph.TreeHelly
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to BRANCHWIDTH

A clique and attached stars encode three-colorability. The three cuts at a central node
of a branch decomposition enforce a balanced coloring of the clique. Conversely, a
coloring yields compatible splits of the edge set that realize the required width bound.

P. D. Seymour and R. Thomas, *Call routing and the ratcatcher*,
Combinatorica 14 (1994), 217–241.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.Branchwidth

open Finset SimpleGraph
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics
open NeighborJoining TreeBridge Splits

private abbrev Edge := ℕ × ℕ

private def incident (e : Edge) (v : ℕ) : Prop := v = e.1 ∨ v = e.2

private instance instDecidableIncident (e : Edge) (v : ℕ) : Decidable (incident e v) := by
  unfold incident
  infer_instance

open scoped Classical in
private noncomputable def boundary {X : Type} [Fintype X]
    (n : ℕ) (e : X → Edge) (S : Finset X) : Finset ℕ :=
  (range n).filter fun v =>
    (∃ j ∈ S, incident (e j) v) ∧ ∃ j ∉ S, incident (e j) v

private theorem mem_boundary {X : Type} [Fintype X] {n : ℕ} {e : X → Edge}
    {S : Finset X} {v : ℕ} :
    v ∈ boundary n e S ↔ v < n ∧
      (∃ j ∈ S, incident (e j) v) ∧ ∃ j ∉ S, incident (e j) v := by
  classical
  simp [boundary]

open scoped Classical in
private theorem boundary_compl {X : Type} [Fintype X]
    (n : ℕ) (e : X → Edge) (S : Finset X) :
    boundary n e Sᶜ = boundary n e S := by
  ext v
  simp only [mem_boundary, mem_compl, not_not]
  tauto

private def treeWidthOK {X : Type} [Fintype X]
    (n K : ℕ) (e : X → Edge) (T : UnrootedBinaryTree X) : Prop :=
  ∀ a b, T.G.Adj a b → (boundary n e (edgeSide T a b)).card ≤ K

private theorem widthOK_of_decomposition {n K m : ℕ} {es : List Edge}
    {G : SimpleGraph (Fin m)} {τ : Fin es.length → Fin m}
    (h : IsBranchDecompositionOfWidth n es K G τ) :
    ∃ T : UnrootedBinaryTree (Fin es.length), treeWidthOK n K es.get T := by
  classical
  have hT : IsBinaryPhylogeneticTree G τ :=
    ⟨h.1, h.2.2.1, h.2.2.2.1, fun x hn =>
      (h.2.1 x).resolve_left fun hd => hn ((h.2.2.2.1 x).mp hd)⟩
  refine ⟨toUnrootedBinaryTree hT, fun a b hab => ?_⟩
  rw [← side_eq_edgeSide hT hab.symm]
  have hs (j : Fin es.length) :
      j ∈ side G τ b a ↔ (G.deleteEdges {s(b, a)}).Reachable b (τ j) := by
    simp only [side, mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  convert h.2.2.2.2 b a hab.symm using 2
  ext v
  simp only [mem_boundary, mem_filter, mem_range]
  constructor
  · rintro ⟨hv, ⟨j, hj, hjv⟩, k, hk, hkv⟩
    exact ⟨hv, ⟨j, (hs j).mp hj, hjv⟩, k, fun hr => hk ((hs k).mpr hr), hkv⟩
  · rintro ⟨hv, ⟨j, hj, hjv⟩, k, hk, hkv⟩
    exact ⟨hv, ⟨j, (hs j).mpr hj, hjv⟩, k, fun hm => hk ((hs k).mp hm), hkv⟩

private theorem decomposition_of_widthOK {n K : ℕ} {es : List Edge}
    (T : UnrootedBinaryTree (Fin es.length)) (h : treeWidthOK n K es.get T) :
    BranchwidthFeasible (n, es, K) := by
  classical
  let f := Fintype.equivFin T.V
  let G := T.G.map f.toEmbedding
  let iso : T.G ≃g G := SimpleGraph.Iso.map f T.G
  let τ (j : Fin es.length) := f (T.label j)
  have ht := iso.isTree_iff.mp T.isTree
  let instGAdj : DecidableRel G.Adj := Classical.decRel _
  have hd (v : T.V) : G.degree (f v) = T.G.degree v := iso.degree_eq v
  refine Or.inr ⟨_, G, τ, ht, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨v, rfl⟩ := f.surjective x
    change G.degree (f v) = 1 ∨ G.degree (f v) = 3
    rw [hd v]
    by_cases hl : T.G.degree v = 1
    · exact Or.inl hl
    · exact Or.inr (T.degree_eq_three v hl)
  · intro j k hjk
    exact T.label.injective (Subtype.ext (f.injective hjk))
  · intro x
    obtain ⟨v, rfl⟩ := f.surjective x
    change G.degree (f v) = 1 ↔ f v ∈ Set.range τ
    rw [hd v]
    constructor
    · intro hdeg
      exact ⟨T.label.symm ⟨v, hdeg⟩, by simp [τ]⟩
    · rintro ⟨j, hj⟩
      have hval := f.injective hj
      rw [← hval]
      exact (T.label j).2
  · intro x y hxy
    obtain ⟨a, rfl⟩ := f.surjective x
    obtain ⟨b, rfl⟩ := f.surjective y
    have hab : T.G.Adj a b := iso.map_rel_iff.mp hxy
    have hs (j : Fin es.length) :
        (G.deleteEdges {s(f a, f b)}).Reachable (f a) (τ j) ↔
          j ∈ edgeSide T b a := by
      rw [reachable_comm, reachable_deleteEdges_iff_dist_lt ht hxy]
      simp only [edgeSide, mem_filter, mem_univ, true_and]
      change G.dist (iso (T.label j)) (iso a) < G.dist (iso (T.label j)) (iso b) ↔ _
      rw [← iso.dist_eq, ← iso.dist_eq]
    convert h b a hab.symm using 2
    ext v
    simp only [mem_boundary, ← hs, incident, mem_filter, mem_range]

private theorem mem_edgeSide_delete {X : Type} [Fintype X] (T : UnrootedBinaryTree X)
    {a b : T.V} (hab : T.G.Adj a b) (j : X) :
    j ∈ edgeSide T b a ↔ (T.G.deleteEdges {s(a, b)}).Reachable (T.label j) a := by
  rw [edgeSide_eq_side T hab.symm]
  classical
  simp only [side, mem_filter, mem_univ, true_and]

/-! ### From a branch decomposition to a balanced coloring -/

private theorem exists_center {X : Type} [Fintype X] (T : UnrootedBinaryTree X)
    {b : ℕ} {e : X → Edge}
    (hc : ∀ v < 3 * b, ∀ w < 3 * b, ∃ j, incident (e j) v ∧ incident (e j) w) :
    ∃ t : T.V, ∀ u, T.G.Adj t u →
      ∀ v < 3 * b, ¬ ∀ j, incident (e j) v → j ∈ edgeSide T t u := by
  classical
  let region (a d : T.V) : Set T.V :=
    ((T.G.deleteEdges {s(a, d)}).connectedComponentMk a).supp
  let P := (univ : Finset (T.V × T.V)).filter fun p =>
    T.G.Adj p.1 p.2 ∧
      ∃ v < 3 * b, ∀ j, incident (e j) v → j ∈ edgeSide T p.2 p.1
  let F := P.image fun p => region p.1 p.2
  have hmem {a d : T.V} (had : T.G.Adj a d) (j : X) :
      (T.label j : T.V) ∈ region a d ↔ j ∈ edgeSide T d a := by
    rw [mem_edgeSide_delete T had]
    change (T.label j : T.V) ∈
      ((T.G.deleteEdges {s(a, d)}).connectedComponentMk a).supp ↔ _
    rw [ConnectedComponent.mem_supp_iff]
    exact ⟨ConnectedComponent.exact, ConnectedComponent.sound⟩
  obtain ⟨t, ht⟩ := T.isTree.exists_forall_mem_of_pairwise_inter_nonempty F (by
    intro S hS
    obtain ⟨⟨a, d⟩, _, rfl⟩ := mem_image.mp hS
    have hconn := (ConnectedComponent.maximal_connected_induce_supp
      ((T.G.deleteEdges {s(a, d)}).connectedComponentMk a)).prop
    let instLocalAuto1 : Nonempty (region a d) := hconn.nonempty
    have hle : (T.G.deleteEdges {s(a, d)}).induce (region a d) ≤
        T.G.induce (region a d) := by
      intro x y hxy
      exact (deleteEdges_le _ : T.G.deleteEdges {s(a, d)} ≤ T.G) hxy
    exact ⟨hconn.preconnected.mono hle⟩) (by
    intro S hS R hR
    obtain ⟨⟨a, d⟩, ha, rfl⟩ := mem_image.mp hS
    obtain ⟨⟨c, f⟩, hd, rfl⟩ := mem_image.mp hR
    obtain ⟨had, v, hv, hv'⟩ := (mem_filter.mp ha).2
    obtain ⟨hcf, w, hw, hw'⟩ := (mem_filter.mp hd).2
    obtain ⟨j, hjv, hjw⟩ := hc v hv w hw
    exact ⟨T.label j, (hmem had j).mpr (hv' j hjv), (hmem hcf j).mpr (hw' j hjw)⟩)
  refine ⟨t, fun u hu v hv hall => ?_⟩
  have hP : (u, t) ∈ P := mem_filter.mpr ⟨mem_univ _, hu.symm, v, hv, hall⟩
  have hr : t ∈ region u t := ht _ (mem_image_of_mem _ hP)
  have hr' : (T.G.deleteEdges {s(u, t)}).Reachable t u :=
    ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hr)
  rw [reachable_deleteEdges_iff_dist_lt T.isTree hu.symm] at hr'
  simp at hr'

private theorem core_center_degree {X : Type} [Fintype X] (T : UnrootedBinaryTree X)
    {b : ℕ} {e : X → Edge} (hb : 0 < b) {t : T.V}
    (ht : ∀ u, T.G.Adj t u →
      ∀ v < 3 * b, ¬ ∀ j, incident (e j) v → j ∈ edgeSide T t u) :
    T.G.degree t = 3 := by
  classical
  apply T.degree_eq_three t
  intro hd
  let a := T.label.symm ⟨t, hd⟩
  have ha : (T.label a : T.V) = t := by simp [a]
  have hpos : 0 < Fintype.card (T.G.neighborSet t) := by
    rw [card_neighborSet_eq_degree, hd]
    decide
  obtain ⟨⟨u, hu⟩⟩ := Fintype.card_pos_iff.mp hpos
  have hside : edgeSide T u t = {a} := by
    have hu' : T.G.Adj t u := hu
    rw [edgeSide_eq_side T hu'.symm]
    have he := side_leaf (isBinaryPhylogeneticTree_of_unrooted T) (z := a)
      (show T.G.Adj (T.label a) u by rw [ha]; exact hu')
    simpa only [ha] using he
  have hsmall : ∃ v < 3 * b, ¬ incident (e a) v := by
    by_contra! hh
    have h0 := hh 0 (by omega)
    have h1 := hh 1 (by omega)
    have h2 := hh 2 (by omega)
    unfold incident at h0 h1 h2
    omega
  obtain ⟨v, hv, hi⟩ := hsmall
  apply ht u hu v hv
  rw [← compl_edgeSide T hu.symm, hside]
  intro j hj
  exact mem_compl.mpr fun h => hi (mem_singleton.mp h ▸ hj)

private theorem fin_three_other (i j : Fin 3) (hij : i ≠ j) :
    ∃ k : Fin 3, ∀ l : Fin 3, l ≠ i → l ≠ j → l = k := by
  fin_cases i <;> fin_cases j <;> first | contradiction | decide

private theorem exists_balanced_color {X : Type} [Fintype X] (T : UnrootedBinaryTree X)
    {n b : ℕ} {e : X → Edge} (hb : 0 < b) (hcore : 3 * b ≤ n)
    (hc : ∀ v < 3 * b, ∀ w < 3 * b, ∃ j, incident (e j) v ∧ incident (e j) w)
    (h : treeWidthOK n (2 * b) e T) :
    ∃ col : ℕ → Fin 3,
      (∀ i, ((range (3 * b)).filter (fun v => col v = i)).card = b) ∧
      ∀ z, 3 * b ≤ z → z < n →
        ∃ i, ∀ j, incident (e j) z →
          ∀ v < 3 * b, incident (e j) v → col v ≠ i := by
  classical
  obtain ⟨t, ht⟩ := exists_center T hc
  have htdeg := core_center_degree T hb ht
  have hpos : 0 < Fintype.card (T.G.neighborSet t) := by
    rw [card_neighborSet_eq_degree, htdeg]
    decide
  obtain ⟨⟨u, hu⟩⟩ := Fintype.card_pos_iff.mp hpos
  change T.G.Adj t u at hu
  let τ (j : X) : T.V := T.label j
  have hnr : t ∉ Set.range τ := by
    rintro ⟨j, hj⟩
    have hdeg := (T.label j).property
    change (T.label j : T.V) = t at hj
    rw [hj, htdeg] at hdeg
    contradiction
  obtain ⟨v, w, hv, hw, _, _, _, _, hunion⟩ :=
    side_eq_union (isBinaryPhylogeneticTree_of_unrooted T) hnr hu
  have hrest : (edgeSide T t u)ᶜ = edgeSide T t v ∪ edgeSide T t w := by
    rw [compl_edgeSide T hu, edgeSide_eq_side T hu.symm,
      edgeSide_eq_side T hv, edgeSide_eq_side T hw]
    exact hunion
  let A : Fin 3 → Finset X := ![edgeSide T t u, edgeSide T t v, edgeSide T t w]
  have hAt (i : Fin 3) : ∃ u, T.G.Adj t u ∧ A i = edgeSide T t u := by
    fin_cases i
    · exact ⟨u, hu, rfl⟩
    · exact ⟨v, hv, rfl⟩
    · exact ⟨w, hw, rfl⟩
  have hA (l : X) : ∃ i, l ∈ A i := by
    by_cases hl : l ∈ edgeSide T t u
    · exact ⟨0, hl⟩
    · have hm := mem_compl.mpr hl
      rw [hrest, mem_union] at hm
      exact hm.elim (fun h => ⟨1, h⟩) (fun h => ⟨2, h⟩)
  let D (i : Fin 3) := (range (3 * b)).filter fun v =>
    ¬ ∃ j ∈ A i, incident (e j) v
  let C (i : Fin 3) := (range (3 * b)).filter fun v =>
    ∃ j ∈ A i, incident (e j) v
  have hC (i : Fin 3) : C i ⊆ boundary n e (A i) := by
    obtain ⟨u, hu, he⟩ := hAt i
    intro v hv
    obtain ⟨hv, hj⟩ := mem_filter.mp hv
    refine mem_boundary.mpr ⟨(mem_range.mp hv).trans_le hcore, hj, ?_⟩
    rw [he]
    obtain ⟨j, hj⟩ := not_forall.mp (ht u hu v (mem_range.mp hv))
    exact ⟨j, (not_imp.mp hj).2, (not_imp.mp hj).1⟩
  have hbound (i : Fin 3) : (boundary n e (A i)).card ≤ 2 * b := by
    obtain ⟨u, hu, he⟩ := hAt i
    rw [he]
    exact h t u hu
  have hsum (i : Fin 3) : (C i).card + (D i).card = 3 * b := by
    simp only [C, D, card_filter_add_card_filter_not, card_range]
  have hD (i : Fin 3) : b ≤ (D i).card := by
    have := (card_le_card (hC i)).trans (hbound i)
    have := hsum i
    omega
  have hdis {i j : Fin 3} (hij : i ≠ j) : Disjoint (D i) (D j) := by
    rw [Finset.disjoint_left]
    intro v hi hj
    obtain ⟨k, hk⟩ := fin_three_other i j hij
    obtain ⟨u, hu, he⟩ := hAt k
    apply ht u hu v (mem_range.mp (mem_filter.mp hi).1)
    rw [← he]
    intro l hl
    obtain ⟨s, hs⟩ := hA l
    have hsi : s ≠ i := fun h => (mem_filter.mp hi).2 ⟨l, h ▸ hs, hl⟩
    have hsj : s ≠ j := fun h => (mem_filter.mp hj).2 ⟨l, h ▸ hs, hl⟩
    exact hk s hsi hsj ▸ hs
  have hs01 : Disjoint (D 0) (D 1) := hdis (by decide)
  have hs02 : Disjoint (D 0) (D 2) := hdis (by decide)
  have hs12 : Disjoint (D 1) (D 2) := hdis (by decide)
  have hs012 : Disjoint (D 0 ∪ D 1) (D 2) := disjoint_union_left.mpr ⟨hs02, hs12⟩
  have hsub : D 0 ∪ D 1 ∪ D 2 ⊆ range (3 * b) :=
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hs012, card_union_of_disjoint hs01, card_range] at hcard
  have heq (i : Fin 3) : (D i).card = b := by
    have h0 := hD 0
    have h1 := hD 1
    have h2 := hD 2
    fin_cases i
    · change (D 0).card = b
      omega
    · change (D 1).card = b
      omega
    · change (D 2).card = b
      omega
  have hcover : D 0 ∪ D 1 ∪ D 2 = range (3 * b) := by
    apply eq_of_subset_of_card_le hsub
    rw [card_union_of_disjoint hs012, card_union_of_disjoint hs01, card_range, heq, heq, heq]
    omega
  have hex (v : ℕ) (hv : v < 3 * b) : ∃ i, v ∈ D i := by
    have hm : v ∈ range (3 * b) := mem_range.mpr hv
    rw [← hcover, mem_union, mem_union] at hm
    rcases hm with (h | h) | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  let col (v : ℕ) : Fin 3 := if hv : v < 3 * b then (hex v hv).choose else 0
  have hcol {v : ℕ} (hv : v < 3 * b) {i : Fin 3} : col v = i ↔ v ∈ D i := by
    have hm : v ∈ D (col v) := by simpa only [col, dite_eq_left hv] using (hex v hv).choose_spec
    exact ⟨fun h => h ▸ hm, fun hi =>
      Classical.byContradiction fun h => Finset.disjoint_left.mp (hdis h) hm hi⟩
  refine ⟨col, fun i => ?_, fun z hz hzn => ?_⟩
  · have he : (range (3 * b)).filter (fun v => col v = i) = D i := by
      ext v
      exact ⟨fun hh => hcol (mem_range.mp (mem_filter.mp hh).1) |>.mp (mem_filter.mp hh).2,
        fun hh => mem_filter.mpr ⟨(mem_filter.mp hh).1,
          (hcol (mem_range.mp (mem_filter.mp hh).1)).mpr hh⟩⟩
    rw [he, heq]
  · have hnot (i : Fin 3) : z ∉ boundary n e (A i) := by
      have hcs := hsum i
      rw [heq] at hcs
      have hh : boundary n e (A i) = C i :=
        (eq_of_subset_of_card_le (hC i) (by have := hbound i; omega)).symm
      rw [hh]
      exact fun hm => (Nat.not_lt.mpr hz) (mem_range.mp (mem_filter.mp hm).1)
    by_cases hed : ∃ j, incident (e j) z
    · obtain ⟨j, hj⟩ := hed
      obtain ⟨i, hi⟩ := hA j
      refine ⟨i, fun l hl v hv hv' he => ?_⟩
      have hm : l ∈ A i := Classical.byContradiction fun hn =>
        hnot i (mem_boundary.mpr ⟨hzn, ⟨j, hi, hj⟩, l, hn, hl⟩)
      exact (mem_filter.mp ((hcol hv).mp he)).2 ⟨l, hm, hv'⟩
    · exact ⟨0, fun j hj => (hed ⟨j, hj⟩).elim⟩

/-! ### From a balanced coloring to a branch decomposition -/

private theorem compatible_options {X : Type} [Fintype X] [DecidableEq X]
    {S A : Finset X} (h : Compatible S A) :
    A ⊆ S ∨ A ⊆ Sᶜ ∨ S ⊆ A ∨ Sᶜ ⊆ A := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl fun j hj => mem_compl.mpr fun hs => Finset.disjoint_left.mp h hs hj)
  · exact Or.inr (Or.inr (Or.inl fun j hj =>
      Classical.byContradiction fun hn => Finset.disjoint_left.mp h hj (mem_compl.mpr hn)))
  · exact Or.inl fun j hj =>
      Classical.byContradiction fun hn => Finset.disjoint_left.mp h (mem_compl.mpr hn) hj
  · exact Or.inr (Or.inr (Or.inr fun j hj =>
      Classical.byContradiction fun hn => Finset.disjoint_left.mp h hj (mem_compl.mpr hn)))

private theorem split_in_three {X : Type} [Fintype X] [DecidableEq X]
    (p : X → Fin 3) (S : Finset X)
    (h : ∀ i, Compatible S (univ.filter fun j => p j = i)) :
    ∃ i, S ⊆ univ.filter (fun j => p j = i) ∨
      Sᶜ ⊆ univ.filter (fun j => p j = i) := by
  classical
  let A (i : Fin 3) := (univ : Finset X).filter fun j => p j = i
  change ∃ i, S ⊆ A i ∨ Sᶜ ⊆ A i
  by_contra! hn
  have hl (i : Fin 3) : A i ⊆ S ∨ A i ⊆ Sᶜ := by
    rcases compatible_options (h i) with hh | hh | hh | hh
    · exact Or.inl hh
    · exact Or.inr hh
    · exact ((hn i).1 hh).elim
    · exact ((hn i).2 hh).elim
  have pair {i j : Fin 3} (hij : i ≠ j) {Q : Finset X}
      (hi : A i ⊆ Qᶜ) (hj : A j ⊆ Qᶜ) : ∃ k, Q ⊆ A k := by
    obtain ⟨k, hk⟩ := fin_three_other i j hij
    refine ⟨k, fun x hx => mem_filter.mpr ⟨mem_univ _, hk _ ?_ ?_⟩⟩
    · intro hx'
      exact (mem_compl.mp (hi (by simp [A, hx']))) hx
    · intro hx'
      exact (mem_compl.mp (hj (by simp [A, hx']))) hx
  have left {i j : Fin 3} (hij : i ≠ j) (hi : A i ⊆ S) (hj : A j ⊆ S) : False := by
    obtain ⟨k, hk⟩ := pair (Q := Sᶜ) hij (by simpa using hi) (by simpa using hj)
    exact (hn k).2 hk
  have right {i j : Fin 3} (hij : i ≠ j) (hi : A i ⊆ Sᶜ) (hj : A j ⊆ Sᶜ) : False := by
    obtain ⟨k, hk⟩ := pair hij hi hj
    exact (hn k).1 hk
  rcases hl 0 with h0 | h0 <;> rcases hl 1 with h1 | h1 <;> rcases hl 2 with h2 | h2
  all_goals first
    | exact left (by decide) h0 h1
    | exact left (by decide) h0 h2
    | exact left (by decide) h1 h2
    | exact right (by decide) h0 h1
    | exact right (by decide) h0 h2
    | exact right (by decide) h1 h2

private theorem exists_widthOK_of_coloring {X : Type} [Fintype X]
    {n b : ℕ} {e : X → Edge} (hb : 3 ≤ b) (hX : 1 < Fintype.card X)
    (hfirst : ∀ j, (e j).1 < 3 * b)
    (hends : ∀ j, (e j).2 < n)
    (hsmall : ∀ z, 3 * b ≤ z → z < n →
      ((univ : Finset X).filter fun j => incident (e j) z).card ≤ 3)
    (col : ℕ → Fin 3)
    (hcolor : ∀ i, ((range (3 * b)).filter fun v => col v = i).card = b)
    (hstars : ∀ z, 3 * b ≤ z → z < n → ∃ i, ∀ j, incident (e j) z →
        ∀ v < 3 * b, incident (e j) v → col v ≠ i) :
    ∃ T : UnrootedBinaryTree X, treeWidthOK n (2 * b) e T := by
  classical
  let star (z : ℕ) := (univ : Finset X).filter fun j => incident (e j) z
  have omitted (a c : Fin 3) : ∃ i : Fin 3, a ≠ i ∧ c ≠ i := by
    fin_cases a <;> fin_cases c <;> decide
  let p (j : X) := if hz : 3 * b ≤ (e j).2 then
      (hstars _ hz (hends j)).choose
    else (omitted (col (e j).1) (col (e j).2)).choose
  have hp (j : X) {v : ℕ} (hv : v < 3 * b) (hi : incident (e j) v) : col v ≠ p j := by
    dsimp only [p]
    split
    · rename_i hz
      exact (hstars _ hz (hends j)).choose_spec j (Or.inr rfl) v hv hi
    · have hh := (omitted (col (e j).1) (col (e j).2)).choose_spec
      rcases hi with rfl | rfl
      · exact hh.1
      · exact hh.2
  let A (i : Fin 3) := (univ : Finset X).filter fun j => p j = i
  let Z := (range n).filter (3 * b ≤ ·)
  let F := ((univ.image A) ∪ Z.image star).filter fun S => S.Nonempty ∧ Sᶜ.Nonempty
  have hz {z : ℕ} (h : z ∈ Z) : 3 * b ≤ z ∧ z < n :=
    ⟨(mem_filter.mp h).2, mem_range.mp (mem_filter.mp h).1⟩
  have hpstar {z : ℕ} (h : z ∈ Z) : star z ⊆ A ((hstars z (hz h).1 (hz h).2).choose) := by
    intro j hj
    have hi : incident (e j) z := (mem_filter.mp hj).2
    have he : (e j).2 = z := by
      rcases hi with he | he
      · exact (Nat.not_lt.mpr (hz h).1 (he ▸ hfirst j)).elim
      · exact he.symm
    subst z
    simp [A, p, (hz h).1]
  have hcomp : ∀ S ∈ F, ∀ U ∈ F, Compatible S U := by
    intro S hS U hU
    have hc {V : Finset X} (hV : V ∈ F) :
        (∃ i, V = A i) ∨ ∃ z ∈ Z, V = star z := by
      rcases mem_union.mp (mem_filter.mp hV).1 with h | h
      · obtain ⟨i, _, rfl⟩ := mem_image.mp h
        exact Or.inl ⟨i, rfl⟩
      · obtain ⟨z, hz, rfl⟩ := mem_image.mp h
        exact Or.inr ⟨z, hz, rfl⟩
    have ha {i j : Fin 3} (hij : i ≠ j) : Disjoint (A i) (A j) := by
      rw [Finset.disjoint_left]
      exact fun l hi hj => hij ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
    have hs (z : ℕ) (hm : z ∈ Z) (i : Fin 3) : Compatible (star z) (A i) := by
      let k := (hstars z (hz hm).1 (hz hm).2).choose
      have hsub : star z ⊆ A k := hpstar hm
      by_cases hki : k = i
      · subst i
        exact Or.inr (Or.inl (Finset.disjoint_left.mpr fun j hj hi => (mem_compl.mp hi) (hsub hj)))
      · exact Or.inl ((ha hki).mono_left hsub)
    rcases hc hS with ⟨i, rfl⟩ | ⟨z, hm, rfl⟩ <;> rcases hc hU with ⟨j, rfl⟩ | ⟨w, hw, rfl⟩
    · by_cases hij : i = j
      · subst j
        exact Or.inr (Or.inl disjoint_compl_right)
      · exact Or.inl (ha hij)
    · exact (hs w hw i).symm
    · exact hs z hm j
    · by_cases hzw : z = w
      · subst w
        exact Or.inr (Or.inl disjoint_compl_right)
      · refine Or.inl (Finset.disjoint_left.mpr fun j hj hk => hzw ?_)
        have hi := (mem_filter.mp hj).2
        have hi' := (mem_filter.mp hk).2
        have hf := hfirst j
        have hz' := (hz hm).1
        have hw' := (hz hw).1
        unfold incident at hi hi'
        omega
  obtain ⟨T, hT⟩ := (splits_equivalence hX F
    (fun _ hS => (mem_filter.mp hS).2)).mpr hcomp
  refine ⟨T, fun a d had => ?_⟩
  let S := edgeSide T a d
  have hS : S ∈ edgeSplits T := mem_image.mpr
    ⟨(a, d), mem_filter.mpr ⟨mem_univ _, had⟩, rfl⟩
  have compat {U : Finset X} (hU : U ∈ univ.image A ∪ Z.image star) : Compatible S U := by
    by_cases hU₁ : U.Nonempty
    · by_cases hU₂ : Uᶜ.Nonempty
      · exact compatible_of_mem_edgeSplits hS (hT (mem_filter.mpr ⟨hU, hU₁, hU₂⟩))
      · exact Or.inr (Or.inl (by rw [not_nonempty_iff_eq_empty.mp hU₂]; simp))
    · exact Or.inl (by rw [not_nonempty_iff_eq_empty.mp hU₁]; simp)
  change (boundary n e S).card ≤ 2 * b
  by_cases hsplit : ∃ z ∈ Z, z ∈ boundary n e S
  · obtain ⟨z, hm, hmid⟩ := hsplit
    obtain ⟨_, ⟨j, hj, hjz⟩, k, hk, hkz⟩ := mem_boundary.mp hmid
    have hjz' : j ∈ star z := mem_filter.mpr ⟨mem_univ _, hjz⟩
    have hkz' : k ∈ star z := mem_filter.mpr ⟨mem_univ _, hkz⟩
    have ho := compatible_options (compat (mem_union_right _ (mem_image_of_mem _ hm)))
    have hsub : S ⊆ star z ∨ Sᶜ ⊆ star z :=
      ho.resolve_left (fun h => hk (h hkz')) |>.resolve_left
        (fun h => (mem_compl.mp (h hjz')) hj)
    have bound {U : Finset X} (hU : U ⊆ star z) : (boundary n e U).card ≤ 2 * b := by
      let fst := (star z).image fun j => (e j).1
      let snd := (star z).image fun j => (e j).2
      have hh : boundary n e U ⊆ fst ∪ snd := by
        intro v hv
        obtain ⟨j, hj, hvj⟩ := (mem_boundary.mp hv).2.1
        rcases hvj with rfl | rfl
        · exact mem_union_left _ (mem_image_of_mem _ (hU hj))
        · exact mem_union_right _ (mem_image_of_mem _ (hU hj))
      have hcut := (card_le_card hh).trans (card_union_le fst snd)
      have hf : fst.card ≤ (star z).card := card_image_le
      have hs : snd.card ≤ (star z).card := card_image_le
      have hz' := hsmall z (hz hm).1 (hz hm).2
      change (star z).card ≤ 3 at hz'
      omega
    rcases hsub with hsub | hsub
    · exact bound hsub
    · simpa only [boundary_compl] using bound hsub
  · obtain ⟨i, hsub⟩ := split_in_three p S fun i =>
      compat (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
    have bound {U : Finset X} (hU : U ⊆ A i) (he : boundary n e U = boundary n e S) :
        (boundary n e U).card ≤ 2 * b := by
      have hh : boundary n e U ⊆ (range (3 * b)).filter (fun v => col v ≠ i) := by
        intro v hv
        obtain ⟨hvn, ⟨j, hj, hvj⟩, _⟩ := mem_boundary.mp hv
        have hv' : v < 3 * b := by
          by_contra! hh'
          exact hsplit ⟨v, mem_filter.mpr ⟨mem_range.mpr hvn, hh'⟩, he ▸ hv⟩
        exact mem_filter.mpr ⟨mem_range.mpr hv', (mem_filter.mp (hU hj)).2 ▸ hp j hv' hvj⟩
      have hc : b + ((range (3 * b)).filter fun v => col v ≠ i).card = 3 * b := by
        simpa only [hcolor, card_range] using
          card_filter_add_card_filter_not (s := range (3 * b)) (fun v => col v = i)
      have hle := card_le_card hh
      omega
    rcases hsub with hsub | hsub
    · exact bound hsub rfl
    · simpa only [boundary_compl] using bound hsub (boundary_compl n e S)

/-! ### The graph of the reduction -/

private abbrev Triple := ℕ × ℕ × ℕ

private def vertices (t : Triple) : List ℕ := [t.1, t.2.1, t.2.2]

private def cliqueEdges (c : ℕ) : List Edge :=
  (List.range c).flatMap fun v => (List.range c).flatMap fun w =>
    if v < w then [(v, w)] else []

private def starEdges (t : Triple) (z : ℕ) : List Edge :=
  [(t.1, z)] ++ (if t.2.1 = t.1 then [] else [(t.2.1, z)]) ++
    (if t.2.2 = t.1 ∨ t.2.2 = t.2.1 then [] else [(t.2.2, z)])

private def gadget (b : ℕ) (stars : List Triple) : BranchwidthInstance :=
  (3 * b + stars.length, cliqueEdges (3 * b) ++ stars.zipIdx.flatMap
    (fun p => starEdges p.1 (3 * b + p.2)), 2 * b)

private theorem mem_cliqueEdges {c v w : ℕ} :
    (v, w) ∈ cliqueEdges c ↔ v < c ∧ w < c ∧ v < w := by
  simp only [cliqueEdges, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, j, hj, he⟩
    split at he
    · simp only [List.mem_singleton, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨hi, hj, by assumption⟩
    · simp at he
  · rintro ⟨hv, hw, hlt⟩
    exact ⟨v, hv, w, hw, by simp [hlt]⟩

private theorem mem_starEdges {t : Triple} {z : ℕ} {e : Edge} :
    e ∈ starEdges t z ↔ e.2 = z ∧ e.1 ∈ vertices t := by
  rcases e with ⟨v, w⟩
  unfold starEdges vertices
  split <;> split <;> simp_all <;> omega

private theorem nodup_starEdges (t : Triple) (z : ℕ) : (starEdges t z).Nodup := by
  unfold starEdges
  split <;> split <;> simp_all [eq_comm]

private theorem mem_gadget {b : ℕ} {stars : List Triple} {v w : ℕ} :
    (v, w) ∈ (gadget b stars).2.1 ↔
      (v < 3 * b ∧ w < 3 * b ∧ v < w) ∨
      ∃ j : Fin stars.length, w = 3 * b + j.val ∧ v ∈ vertices (stars.get j) := by
  simp only [gadget, List.mem_append, mem_cliqueEdges, List.mem_flatMap, mem_starEdges]
  apply or_congr_right
  constructor
  · rintro ⟨⟨t, j⟩, ht, hw, hv⟩
    have hget := List.mem_zipIdx_iff_getElem?.mp ht
    obtain ⟨hj, he⟩ := List.getElem?_eq_some_iff.mp hget
    refine ⟨⟨j, hj⟩, hw, ?_⟩
    have he' : stars.get (⟨j, hj⟩ : Fin stars.length) = t := he
    rw [he']
    exact hv
  · rintro ⟨j, rfl, hv⟩
    exact ⟨(stars.get j, j.val), List.mem_zipIdx_iff_getElem?.mpr (by simp),
      rfl, hv⟩

private theorem gadget_nodup {b : ℕ} {stars : List Triple} :
    (gadget b stars).2.1.Nodup := by
  unfold gadget
  apply List.nodup_append.mpr
  refine ⟨?_, ?_, ?_⟩
  · apply List.nodup_flatMap.mpr
    refine ⟨fun v _ => List.nodup_flatMap.mpr ⟨fun w _ => by split <;> simp, ?_⟩, ?_⟩
    · refine (List.nodup_range).imp fun {u w} hne => ?_
      intro e he hf
      dsimp only at he hf
      split at he <;> split at hf <;> simp_all
    · refine (List.nodup_range).imp fun {v w} hne => ?_
      intro e he hf
      simp only [List.mem_flatMap] at he hf
      obtain ⟨u, _, hu⟩ := he
      obtain ⟨z, _, hz⟩ := hf
      split at hu <;> split at hz <;> simp_all
  · apply List.nodup_flatMap.mpr
    refine ⟨fun p _ => nodup_starEdges p.1 _, ?_⟩
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij e he hf
    rw [mem_starEdges] at he hf
    simp only [List.getElem_zipIdx, Nat.zero_add] at he hf
    omega
  · rintro ⟨v, w⟩ he f hf rfl
    have hu := (mem_cliqueEdges.mp he).2.1
    obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hf
    have hw := (mem_starEdges.mp hp).1
    omega

private theorem gadget_wf {b : ℕ} {stars : List Triple}
    (hs : ∀ t ∈ stars, ∀ v ∈ vertices t, v < 3 * b) :
    WellFormed (gadget b stars) := by
  refine ⟨gadget_nodup, ?_⟩
  rintro ⟨v, w⟩ he
  have hbounds {v w : ℕ} (h : (v, w) ∈ (gadget b stars).2.1) :
      v < w ∧ w < 3 * b + stars.length := by
    rcases mem_gadget.mp h with ⟨_, hw, hvw⟩ | ⟨j, rfl, hv⟩
    · exact ⟨hvw, by omega⟩
    · have := hs _ (List.get_mem _ _) _ hv
      exact ⟨by omega, by have := j.isLt; omega⟩
  obtain ⟨hv, hw⟩ := hbounds he
  exact ⟨hv.trans hw, hw, hv.ne, fun hr => hv.not_gt (hbounds hr).1⟩

private theorem gadget_core {b : ℕ} {stars : List Triple} (hb : 0 < b)
    {v w : ℕ} (hv : v < 3 * b) (hw : w < 3 * b) :
    ∃ j : Fin (gadget b stars).2.1.length,
      incident ((gadget b stars).2.1.get j) v ∧ incident ((gadget b stars).2.1.get j) w := by
  have edge (x y : ℕ) (hx : x < 3 * b) (hy : y < 3 * b) (hxy : x < y) :
      ∃ j : Fin (gadget b stars).2.1.length, (gadget b stars).2.1.get j = (x, y) := by
    have hm := (mem_gadget (stars := stars)).mpr (Or.inl ⟨hx, hy, hxy⟩)
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
    exact ⟨i, hi⟩
  rcases lt_trichotomy v w with h | rfl | h
  · obtain ⟨j, hj⟩ := edge v w hv hw h
    refine ⟨j, ?_, ?_⟩ <;> rw [hj]
    · exact Or.inl rfl
    · exact Or.inr rfl
  · by_cases h0 : v = 0
    · subst v
      obtain ⟨j, hj⟩ := edge 0 1 hv (by omega) (by decide)
      refine ⟨j, ?_, ?_⟩ <;> rw [hj] <;> exact Or.inl rfl
    · obtain ⟨j, hj⟩ := edge 0 v (by omega) hv (by omega)
      refine ⟨j, ?_, ?_⟩ <;> rw [hj] <;> exact Or.inr rfl
  · obtain ⟨j, hj⟩ := edge w v hw hv h
    refine ⟨j, ?_, ?_⟩ <;> rw [hj]
    · exact Or.inr rfl
    · exact Or.inl rfl

private theorem gadget_length {b : ℕ} {stars : List Triple} (hb : 0 < b) :
    1 < (gadget b stars).2.1.length := by
  let E := (gadget b stars).2.1
  have h1 : (0, 1) ∈ E := mem_gadget.mpr (Or.inl ⟨by omega, by omega, by decide⟩)
  have h2 : (0, 2) ∈ E := mem_gadget.mpr (Or.inl ⟨by omega, by omega, by decide⟩)
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp h1
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp h2
  have hn : i ≠ j := by
    rintro rfl
    exact (by decide : (0, 1) ≠ (0, 2)) (hi.symm.trans hj)
  have := i.isLt
  have := j.isLt
  have hval : i.val ≠ j.val := fun he => hn (Fin.ext he)
  change 1 < E.length
  omega

private def omits (col : ℕ → Fin 3) (t : Triple) : Prop :=
  ∃ i, ∀ v ∈ vertices t, col v ≠ i

private theorem gadget_feasible_iff {b : ℕ} {stars : List Triple} (hb : 3 ≤ b)
    (hs : ∀ t ∈ stars, ∀ v ∈ vertices t, v < 3 * b) :
    BranchwidthFeasible (gadget b stars) ↔
      ∃ col : ℕ → Fin 3, (∀ i, ((range (3 * b)).filter (fun v => col v = i)).card = b) ∧
        ∀ t ∈ stars, omits col t := by
  classical
  let g := gadget b stars
  let e := g.2.1.get
  have hend (j : Fin g.2.1.length) : (e j).1 < 3 * b := by
    rcases mem_gadget.mp (List.get_mem _ j) with ⟨h, _, _⟩ | ⟨k, _, h⟩
    · exact h
    · exact hs _ (List.get_mem _ k) _ h
  have hstar {k : Fin stars.length} {v : ℕ} (hv : v ∈ vertices (stars.get k)) :
      ∃ j : Fin g.2.1.length, e j = (v, 3 * b + k.val) :=
    List.mem_iff_get.mp (mem_gadget.mpr (Or.inr ⟨k, rfl, hv⟩))
  have hdecode {j : Fin g.2.1.length} {z : ℕ} (hz : 3 * b ≤ z)
      (hi : incident (e j) z) :
      ∃ k : Fin stars.length, z = 3 * b + k.val ∧
        (e j).2 = z ∧ (e j).1 ∈ vertices (stars.get k) := by
    have he : (e j).2 = z := hi.elim (fun h => by have := hend j; omega) Eq.symm
    have hm : (e j) ∈ g.2.1 := List.get_mem _ _
    have hpair : (e j) = ((e j).1, (e j).2) := Prod.eta _
    rw [hpair] at hm
    rcases mem_gadget.mp hm with ⟨_, hh, _⟩ | ⟨k, hk, hv⟩
    · omega
    · exact ⟨k, he ▸ hk, he, hv⟩
  have hlen := gadget_length (stars := stars) (by omega : 0 < b)
  constructor
  · rintro (h | ⟨_, G, τ, h⟩)
    · omega
    obtain ⟨T, hT⟩ := widthOK_of_decomposition h
    obtain ⟨col, hcard, hc⟩ :=
      exists_balanced_color T (by omega : 0 < b) (by simp [gadget])
        (fun _ hv _ hw => gadget_core (by omega) hv hw) hT
    refine ⟨col, hcard, fun t ht => ?_⟩
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp ht
    obtain ⟨i, hi⟩ := hc (3 * b + k.val) (by omega) (by
      change 3 * b + k.val < 3 * b + stars.length
      exact Nat.add_lt_add_left k.isLt _)
    refine ⟨i, fun v hv => ?_⟩
    obtain ⟨j, hj⟩ := hstar hv
    refine hi j ?_ v (hs _ (List.get_mem _ k) _ hv) ?_
    · change incident (e j) _
      rw [hj]
      exact Or.inr rfl
    · change incident (e j) _
      rw [hj]
      exact Or.inl rfl
  · rintro ⟨col, hcard, hc⟩
    have hsmall (z : ℕ) (hz : 3 * b ≤ z) (hzn : z < g.1) :
        ((univ : Finset (Fin g.2.1.length)).filter fun j => incident (e j) z).card ≤ 3 := by
      let k : Fin stars.length := ⟨z - 3 * b, by
        change z < 3 * b + stars.length at hzn
        omega⟩
      have hmem {j : Fin g.2.1.length} (hj : incident (e j) z) :
          (e j).2 = z ∧ (e j).1 ∈ vertices (stars.get k) := by
        obtain ⟨l, hl, hsnd, hv⟩ := hdecode hz hj
        have he : l = k := Fin.ext (by dsimp [k]; omega)
        exact ⟨hsnd, he ▸ hv⟩
      have hcard' : (vertices (stars.get k)).toFinset.card ≤ 3 := by
        simpa [vertices] using List.toFinset_card_le (vertices (stars.get k))
      refine le_trans (card_le_card_of_injOn (fun j => (e j).1) ?_ ?_) hcard'
      · intro j hj
        exact List.mem_toFinset.mpr (hmem (mem_filter.mp hj).2).2
      · intro j hj l hl he
        have he' : e j = e l := Prod.ext he
          ((hmem (mem_filter.mp hj).2).1.trans (hmem (mem_filter.mp hl).2).1.symm)
        exact (List.nodup_iff_injective_get.mp gadget_nodup) he'
    obtain ⟨T, hT⟩ := exists_widthOK_of_coloring hb (by simpa using hlen) hend
      (fun j => ((gadget_wf hs).2 _ (List.get_mem _ j)).2.1) hsmall col hcard (by
        intro z hz _
        by_cases he : ∃ j, incident (e j) z
        · obtain ⟨j, hj⟩ := he
          obtain ⟨k, hk, _, _⟩ := hdecode hz hj
          obtain ⟨i, hi⟩ := hc _ (List.get_mem _ k)
          refine ⟨i, fun l hl v hv hv' => ?_⟩
          obtain ⟨k', hk', h2, hmem⟩ := hdecode hz hl
          have hk'' : k' = k := Fin.ext (by omega)
          rcases hv' with he | he
          · exact hi v (he.symm ▸ hk'' ▸ hmem)
          · omega
        · exact ⟨0, fun j hj => (he ⟨j, hj⟩).elim⟩)
    exact decomposition_of_widthOK T hT

open Cslib.Complexity.Karp

/-! ### Encoding three-colorability by stars -/

private def budget (d : ℕ) : ℕ := 2 * d + 3

private def payload (d x : ℕ) : ℕ := 3 * (d + 3) + 3 * x

private def palette : List Triple := [(0, 1, 2), (1, 2, 0), (2, 0, 1)]

-- Every vertex of an anchor class must have the color of that class's representative.
private def anchorTests (d : ℕ) : List Triple :=
  (List.range 3).flatMap fun c => (List.range (d + 3)).flatMap fun j =>
    (List.range (3 * budget d)).map fun v => (c, 3 * j + c, v)

-- The three tests for a palette entry forbid the endpoints from sharing its first color.
private def edgeTests (d n : ℕ) (e : Edge) (j : ℕ) (t : Triple) : List Triple :=
  let z := payload d (n + 3 * j + t.1)
  [(z, t.2.1, t.2.2), (payload d e.1, z, t.2.1), (payload d e.2, z, t.2.2)]

private def tests (n : ℕ) (es : List Edge) : List Triple :=
  let d := n + 3 * es.length
  anchorTests d ++ es.zipIdx.flatMap fun p => palette.flatMap (edgeTests d n p.1 p.2)

private theorem tests_bounds {n : ℕ} {es : List Edge}
    (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    ∀ t ∈ tests n es, ∀ v ∈ vertices t, v < 3 * budget (n + 3 * es.length) := by
  intro t ht v hv
  simp only [tests, List.mem_append, List.mem_flatMap, anchorTests,
    List.mem_range, List.mem_map] at ht
  rcases ht with ⟨c, hc, j, hj, w, hw, rfl⟩ | ⟨⟨e, j⟩, hj, q, hq, ht⟩
  · simp only [vertices, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> unfold budget at * <;> omega
  · have hget := List.mem_zipIdx_iff_getElem?.mp hj
    have hlt := (List.getElem?_eq_some_iff.mp hget).1
    obtain ⟨h1, h2⟩ := h e (List.mem_of_getElem? hget)
    simp only [palette, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;>
      simp only [edgeTests, List.mem_cons, List.not_mem_nil, or_false] at ht <;>
      rcases ht with rfl | rfl | rfl <;>
      simp only [vertices, List.mem_cons, List.not_mem_nil, or_false] at hv <;>
      rcases hv with rfl | rfl | rfl <;> simp only [budget, payload] <;> omega

private theorem anchorTest_mem {n : ℕ} {es : List Edge} {c j v : ℕ}
    (hc : c < 3) (hj : j < n + 3 * es.length + 3)
    (hv : v < 3 * budget (n + 3 * es.length)) :
    (c, 3 * j + c, v) ∈ tests n es := by
  apply List.mem_append_left
  exact List.mem_flatMap.mpr ⟨c, List.mem_range.mpr hc,
    List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj,
      List.mem_map.mpr ⟨v, List.mem_range.mpr hv, rfl⟩⟩⟩

private theorem edgeTest_mem {n : ℕ} {es : List Edge} (j : Fin es.length)
    {q t : Triple} (hq : q ∈ palette)
    (ht : t ∈ edgeTests (n + 3 * es.length) n (es.get j) j.val q) :
    t ∈ tests n es :=
  List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨(es.get j, j.val), List.mem_zipIdx_iff_getElem?.mpr (by simp),
      List.mem_flatMap.mpr ⟨q, hq, ht⟩⟩)

private theorem omits_iff (col : ℕ → Fin 3) (x y z : ℕ) :
    omits col (x, y, z) ↔ col x = col y ∨ col x = col z ∨ col y = col z := by
  simp only [omits, vertices, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq]
  generalize col x = a
  generalize col y = b
  generalize col z = c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private theorem missing_color (a b : Fin 3) : ∃ i : Fin 3, i ≠ a ∧ i ≠ b := by
  fin_cases a <;> fin_cases b <;> decide

private theorem anchor_constant {n : ℕ} {es : List Edge} {col : ℕ → Fin 3}
    (hsize : ∀ i, ((range (3 * budget (n + 3 * es.length))).filter
      (fun v => col v = i)).card = budget (n + 3 * es.length))
    (h : ∀ t ∈ tests n es, omits col t)
    {c j : ℕ} (hc : c < 3) (hj : j < n + 3 * es.length + 3) :
    col (3 * j + c) = col c := by
  by_contra he
  obtain ⟨i, h1, h2⟩ := missing_color (col c) (col (3 * j + c))
  have hne : ((range (3 * budget (n + 3 * es.length))).filter
      (fun v => col v = i)).Nonempty := by
    rw [← card_pos, hsize]
    unfold budget
    omega
  obtain ⟨v, hv⟩ := hne
  obtain ⟨hv, heq⟩ := mem_filter.mp hv
  have ho := (omits_iff col c _ v).mp (h _ (anchorTest_mem hc hj (mem_range.mp hv)))
  rw [heq] at ho
  exact ho.elim (fun hh => he hh.symm) fun hh => hh.elim (h1 ·.symm) (h2 ·.symm)

private theorem anchors_distinct {n : ℕ} {es : List Edge} {col : ℕ → Fin 3}
    (hsize : ∀ i, ((range (3 * budget (n + 3 * es.length))).filter
      (fun v => col v = i)).card = budget (n + 3 * es.length))
    (h : ∀ t ∈ tests n es, omits col t) :
    Function.Injective (fun c : Fin 3 => col c.val) := by
  intro a b he
  by_contra hne
  let d := n + 3 * es.length
  let L (c : Fin 3) := (range (d + 3)).image fun j => 3 * j + c.val
  have hcard (c : Fin 3) : (L c).card = d + 3 := by
    change ((range (d + 3)).image fun j => 3 * j + c.val).card = d + 3
    rw [card_image_of_injective _ (fun i j h => by omega), card_range]
  have hdis : Disjoint (L a) (L b) := by
    rw [Finset.disjoint_left]
    intro v hv hw
    obtain ⟨i, _, hi⟩ := mem_image.mp hv
    obtain ⟨j, _, hj⟩ := mem_image.mp hw
    apply hne
    apply Fin.ext
    have := a.isLt
    have := b.isLt
    omega
  have hsub (c : Fin 3) : L c ⊆ (range (3 * budget d)).filter (fun v => col v = col c.val) := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    have hj' := mem_range.mp hj
    refine mem_filter.mpr ⟨mem_range.mpr ?_, anchor_constant hsize h c.isLt hj'⟩
    have := c.isLt
    unfold budget
    omega
  change col a.val = col b.val at he
  have hsubb := hsub b
  rw [← he] at hsubb
  have hs := card_le_card (union_subset (hsub a) hsubb)
  rw [card_union_of_disjoint hdis, hcard, hcard] at hs
  change _ ≤ ((range (3 * budget (n + 3 * es.length))).filter
    (fun v => col v = col a.val)).card at hs
  rw [hsize] at hs
  unfold d budget at hs
  omega

private theorem payload_colorable {n : ℕ} {es : List Edge} {col : ℕ → Fin 3}
    (hsize : ∀ i, ((range (3 * budget (n + 3 * es.length))).filter
      (fun v => col v = i)).card = budget (n + 3 * es.length))
    (h : ∀ t ∈ tests n es, omits col t) :
    (edgeGraph n es).Colorable 3 := by
  let d := n + 3 * es.length
  have ha := anchors_distinct hsize h
  have hs := Finite.injective_iff_surjective.mp ha
  have valid (j : Fin es.length) :
      col (payload d (es.get j).1) ≠ col (payload d (es.get j).2) := by
    intro eq
    obtain ⟨c, hc⟩ := hs (col (payload d (es.get j).1))
    have hc' : col c.val = col (payload d (es.get j).2) := hc.trans eq
    let q : Triple := (c.val, (c + 1 : Fin 3).val, (c + 2 : Fin 3).val)
    have hq : q ∈ palette := by fin_cases c <;> decide
    let z := payload d (n + 3 * j.val + c.val)
    have hz := (omits_iff col z q.2.1 q.2.2).mp
      (h _ (edgeTest_mem j hq (by simp [edgeTests, q, z, d])))
    have hx := (omits_iff col (payload d (es.get j).1) z q.2.1).mp
      (h _ (edgeTest_mem j hq (by simp [edgeTests, q, z, d])))
    have hy := (omits_iff col (payload d (es.get j).2) z q.2.2).mp
      (h _ (edgeTest_mem j hq (by simp [edgeTests, q, z, d])))
    have hca : c ≠ c + 1 := by fin_cases c <;> decide
    have hcb : c ≠ c + 2 := by fin_cases c <;> decide
    have hab : c + 1 ≠ c + 2 := by fin_cases c <;> decide
    change col z = col (c + 1 : Fin 3).val ∨ col z = col (c + 2 : Fin 3).val ∨
      col (c + 1 : Fin 3).val = col (c + 2 : Fin 3).val at hz
    rw [← hc] at hx
    rw [← hc'] at hy
    have ha' : col c.val ≠ col q.2.1 := fun h => hca (ha h)
    have hb' : col c.val ≠ col q.2.2 := fun h => hcb (ha h)
    have hab' : col q.2.1 ≠ col q.2.2 := fun h => hab (ha h)
    change col z = col q.2.1 ∨ col z = col q.2.2 ∨
      col q.2.1 = col q.2.2 at hz
    rcases hz with hz | hz | hz
    · rcases hy with hy | hy | hy
      · exact ha' (hy.trans hz)
      · exact hb' hy
      · exact hab' (hz.symm.trans hy)
    · rcases hx with hx | hx | hx
      · exact hb' (hx.trans hz)
      · exact ha' hx
      · exact hab' (hx.symm.trans hz)
    · exact hab' hz
  refine ⟨SimpleGraph.Coloring.mk (fun v => col (payload d v.val)) ?_⟩
  intro v w hvw
  change v ≠ w ∧ ((v.val, w.val) ∈ es ∨ (w.val, v.val) ∈ es) at hvw
  rcases hvw.2 with hmem | hmem
  · obtain ⟨j, hj⟩ := List.mem_iff_get.mp hmem
    have hv := valid j
    rw [hj] at hv
    exact hv
  · obtain ⟨j, hj⟩ := List.mem_iff_get.mp hmem
    have hv := valid j
    rw [hj] at hv
    exact hv.symm

private def extendColor (d : ℕ) (p : ℕ → Fin 3) (v : ℕ) : Fin 3 :=
  (if v / 3 < d + 3 then 0 else p (v / 3 - (d + 3))) + ⟨v % 3, Nat.mod_lt _ (by decide)⟩

private theorem extend_anchor (d : ℕ) (p : ℕ → Fin 3) (c : Fin 3)
    {j : ℕ} (hj : j < d + 3) : extendColor d p (3 * j + c.val) = c := by
  have hdiv : (3 * j + c.val) / 3 = j := by have := c.isLt; omega
  have hmod : (3 * j + c.val) % 3 = c.val := by have := c.isLt; omega
  simp [extendColor, hdiv, hmod, hj]

private theorem extend_payload (d : ℕ) (p : ℕ → Fin 3) (x : ℕ) :
    extendColor d p (payload d x) = p x := by
  have hdiv : payload d x / 3 = d + 3 + x := by unfold payload; omega
  have hmod : payload d x % 3 = 0 := by unfold payload; omega
  simp [extendColor, hdiv, hmod]

private theorem extend_balanced (d : ℕ) (p : ℕ → Fin 3) (i : Fin 3) :
    ((range (3 * budget d)).filter (fun v => extendColor d p v = i)).card = budget d := by
  classical
  trans (range (budget d)).card
  swap
  · exact card_range _
  refine card_bij (fun v _ => v / 3) ?_ ?_ ?_
  · intro v hv
    have hv' := mem_range.mp (mem_filter.mp hv).1
    exact mem_range.mpr (by omega)
  · intro v hv w hw hdiv
    have h1 := (mem_filter.mp hv).2
    have h2 := (mem_filter.mp hw).2
    unfold extendColor at h1 h2
    rw [hdiv] at h1
    have he := add_left_cancel (h1.trans h2.symm)
    have hm := congrArg Fin.val he
    dsimp at hm
    omega
  · intro j hj
    let a : Fin 3 := if j < d + 3 then 0 else p (j - (d + 3))
    let c := i - a
    have hc := c.isLt
    have hdiv : (3 * j + c.val) / 3 = j := by omega
    have hmod : (3 * j + c.val) % 3 = c.val := by omega
    refine ⟨3 * j + c.val, mem_filter.mpr ⟨mem_range.mpr (by
      have := mem_range.mp hj
      omega), ?_⟩, hdiv⟩
    simp [extendColor, hdiv, hmod, c, a]

private theorem color_extends {n : ℕ} {es : List Edge}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (h : (edgeGraph n es).Colorable 3) :
    ∃ col : ℕ → Fin 3, (∀ i, ((range (3 * budget (n + 3 * es.length))).filter
      (fun v => col v = i)).card = budget (n + 3 * es.length)) ∧
        ∀ t ∈ tests n es, omits col t := by
  obtain ⟨f⟩ := h
  let d := n + 3 * es.length
  let color (x : ℕ) : Fin 3 := if hx : x < n then f ⟨x, hx⟩ else 0
  let p (x : ℕ) : Fin 3 :=
    if x < n then color x
    else if hj : (x - n) / 3 < es.length then
      let c : Fin 3 := ⟨(x - n) % 3, Nat.mod_lt _ (by decide)⟩
      if color es[(x - n) / 3].1 = c then c + 1 else c + 2
    else 0
  let col := extendColor d p
  have hp (x : ℕ) (hx : x < n) : col (payload d x) = color x := by
    simp [col, extend_payload, p, hx]
  have haux (j : Fin es.length) (c : Fin 3) :
      col (payload d (n + 3 * j.val + c.val)) =
        if color (es.get j).1 = c then c + 1 else c + 2 := by
    have hc := c.isLt
    have hn : ¬ n + 3 * j.val + c.val < n := by omega
    have hdiv : (n + 3 * j.val + c.val - n) / 3 = j.val := by omega
    have hmod : (n + 3 * j.val + c.val - n) % 3 = c.val := by omega
    simp [col, extend_payload, p, hn, hdiv, hmod, j.isLt]
  have han {c : Fin 3} : col c.val = c := by
    simpa [col] using extend_anchor d p c (j := 0) (by omega)
  have other (c x : Fin 3) (h : x ≠ c) : x = c + 1 ∨ x = c + 2 := by
    fin_cases c <;> fin_cases x <;> first | contradiction | decide
  refine ⟨col, extend_balanced d p, fun t ht => ?_⟩
  simp only [tests, List.mem_append, List.mem_flatMap, anchorTests,
    List.mem_range, List.mem_map] at ht
  rcases ht with ⟨c, hc, j, hj, v, _, rfl⟩ | ⟨⟨e, j⟩, hj, q, hq, ht⟩
  · let i : Fin 3 := ⟨c, hc⟩
    apply (omits_iff _ _ _ _).mpr
    exact Or.inl ((han (c := i)).trans ((extend_anchor d p i hj).symm))
  · have hget : es[j]? = some e := List.mem_zipIdx_iff_getElem?.mp hj
    obtain ⟨h1, h2, h12⟩ := hb e (List.mem_of_getElem? hget)
    obtain ⟨hidx, hget⟩ := List.getElem?_eq_some_iff.mp hget
    change es[j] = e at hget
    subst e
    let j' : Fin es.length := ⟨j, hidx⟩
    change (es.get j').1 < n at h1
    change (es.get j').2 < n at h2
    change (es.get j').1 ≠ (es.get j').2 at h12
    have hf : color (es.get j').1 ≠ color (es.get j').2 := by
      simp only [color, dite_eq_left h1, dite_eq_left h2]
      apply f.valid
      exact ⟨fun he => h12 (congrArg Fin.val he), Or.inl (List.get_mem _ j')⟩
    obtain ⟨c, rfl⟩ : ∃ c : Fin 3,
        q = (c.val, (c + 1 : Fin 3).val, (c + 2 : Fin 3).val) := by
      simp only [palette, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    let z := payload d (n + 3 * j'.val + c.val)
    have hz := haux j' c
    have hx := hp (es.get j').1 h1
    have hy := hp (es.get j').2 h2
    change col z = _ at hz
    change t ∈ [(z, (c + 1 : Fin 3).val, (c + 2 : Fin 3).val),
      (payload d (es.get j').1, z, (c + 1 : Fin 3).val),
      (payload d (es.get j').2, z, (c + 2 : Fin 3).val)] at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    by_cases hc : color (es.get j').1 = c
    · rw [ite_eq_left hc] at hz
      have hy' : color (es.get j').2 ≠ c := fun h => hf (hc.trans h.symm)
      rcases ht with rfl | rfl | rfl
      · exact (omits_iff _ _ _ _).mpr (Or.inl (hz.trans han.symm))
      · exact (omits_iff _ _ _ _).mpr (Or.inr (Or.inr (hz.trans han.symm)))
      · rw [omits_iff, hy, hz, han]
        exact (other c _ hy').imp id Or.inl
    · rw [ite_eq_right hc] at hz
      rcases ht with rfl | rfl | rfl
      · exact (omits_iff _ _ _ _).mpr (Or.inr (Or.inl (hz.trans han.symm)))
      · rw [omits_iff, hx, hz, han]
        rcases other c _ hc with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
      · exact (omits_iff _ _ _ _).mpr (Or.inr (Or.inr (hz.trans han.symm)))

private def colorTarget (n : ℕ) (es : List Edge) : BranchwidthInstance :=
  gadget (budget (n + 3 * es.length)) (tests n es)

private theorem colorTarget_correct {n : ℕ} {es : List Edge}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    branchwidthDec (MetaMathlibExt.BitstringEncoding.bitEncode (colorTarget n es)) =
      col3Dec (encodeE n es) := by
  classical
  have hbounds : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  have hs := tests_bounds hbounds
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true]
  simp only [branchwidthDec, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode,
    decide_eq_true_eq, colorTarget, gadget_wf hs, true_and]
  rw [gadget_feasible_iff (by unfold budget; omega) hs]
  exact ⟨fun ⟨c, hc, h⟩ => ⟨hbounds, payload_colorable hc h⟩,
    fun h => color_extends hb h.2⟩

section PolynomialTime

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop

private theorem raw_add {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun x => f x + g x := by
  obtain ⟨F, hF, hFe⟩ := hf
  obtain ⟨G, hG, hGe⟩ := hg
  exact ⟨_, polyEncodeAdd hF hG, fun x => by
    simp [hFe, hGe, BinaryNatEncoding.bitEncode_nat, decode_encodeNat]⟩

private theorem raw_scale {α : Type} [BitstringEncoding α] {f : α → ℕ}
    (c : ℕ) (hf : PolyRaw f) : PolyRaw fun x => c * f x := by
  obtain ⟨F, hF, hFe⟩ := hf
  exact ⟨_, polyEncodeMul (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
    (encodeNat c)) hF, fun x => by
      simp [hFe, BinaryNatEncoding.bitEncode_nat, decode_encodeNat]⟩

private theorem raw_lt {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun x => decide (f x < g x) :=
  (hf.pair hg).comp PolyRaw.natLt

private theorem raw_eq {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun x => decide (f x = g x) :=
  (hf.pair hg).comp PolyRaw.natEq

private theorem raw_clique {α : Type} [BitstringEncoding α] {c : α → ℕ}
    (h : PolyRaw fun x => List.range (c x)) : PolyRaw fun x => cliqueEdges (c x) := by
  unfold cliqueEdges
  refine PolyRaw.listFlatMap (f := fun x v => (List.range (c x)).flatMap fun w =>
    if v < w then [(v, w)] else []) h ?_
  refine PolyRaw.listFlatMap (f := fun (x : α × ℕ) w => if x.2 < w then [(x.2, w)] else [])
    (PolyRaw.fst.comp h) ?_
  change PolyRaw (fun x : (α × ℕ) × ℕ => if x.1.2 < x.2 then [(x.1.2, x.2)] else [])
  have hv : PolyRaw (fun x : (α × ℕ) × ℕ => x.1.2) := PolyRaw.fst.comp PolyRaw.snd
  have hw : PolyRaw (fun x : (α × ℕ) × ℕ => x.2) := PolyRaw.snd
  exact (PolyRaw.ite (raw_lt hv hw) ((hv.pair hw).singleton) PolyRaw.nil).congr
    fun x => by simp

private theorem raw_star {α : Type} [BitstringEncoding α] {t : α → Triple} {z : α → ℕ}
    (ht : PolyRaw t) (hz : PolyRaw z) : PolyRaw fun x => starEdges (t x) (z x) := by
  have ha := ht.comp PolyRaw.fst
  have hb := ht.comp (PolyRaw.snd.comp PolyRaw.fst)
  have hc := ht.comp (PolyRaw.snd.comp PolyRaw.snd)
  have h1 := (ha.pair hz).singleton
  have h2 := PolyRaw.ite (raw_eq hb ha) PolyRaw.nil (hb.pair hz).singleton
  have h3 := PolyRaw.ite (PolyRaw.boolOp Bool.or (raw_eq hc ha) (raw_eq hc hb))
    PolyRaw.nil (hc.pair hz).singleton
  refine ((h1.append h2).append h3).congr fun x => ?_
  simp [starEdges, Bool.or_eq_true]

private theorem raw_gadget {α : Type} [BitstringEncoding α]
    {b : α → ℕ} {stars : α → List Triple} (hb : PolyRaw b) (hs : PolyRaw stars)
    (hc : PolyRaw fun x => List.range (3 * b x)) :
    PolyRaw fun x => gadget (b x) (stars x) := by
  have hcore := raw_scale 3 hb
  have hstar : PolyRaw (fun x : α × (Triple × ℕ) => starEdges x.2.1 (3 * b x.1 + x.2.2)) :=
    raw_star (PolyRaw.snd.comp PolyRaw.fst)
      (raw_add (PolyRaw.fst.comp hcore) (PolyRaw.snd.comp PolyRaw.snd))
  exact (raw_add hcore (hs.comp PolyRaw.length)).pair
    (((raw_clique hc).append (PolyRaw.listFlatMapIdx hs hstar)).pair (raw_scale 2 hb))

private theorem raw_anchors {α : Type} [BitstringEncoding α] {d : α → ℕ}
    (hj : PolyRaw fun x => List.range (d x + 3))
    (hv : PolyRaw fun x => List.range (3 * budget (d x))) :
    PolyRaw fun x => anchorTests (d x) := by
  unfold anchorTests
  refine PolyRaw.listFlatMap (f := fun x c => (List.range (d x + 3)).flatMap fun j =>
    (List.range (3 * budget (d x))).map fun v => (c, 3 * j + c, v))
    (PolyRaw.const (List.range 3)) ?_
  refine PolyRaw.listFlatMap (f := fun (x : α × ℕ) j =>
    (List.range (3 * budget (d x.1))).map fun v => (x.2, 3 * j + x.2, v))
    (PolyRaw.fst.comp hj) ?_
  refine PolyRaw.listMap (f := fun (x : (α × ℕ) × ℕ) v => (x.1.2, 3 * x.2 + x.1.2, v))
    ((PolyRaw.fst.comp PolyRaw.fst).comp hv) ?_
  have hc : PolyRaw (fun x : ((α × ℕ) × ℕ) × ℕ => x.1.1.2) :=
    PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.snd)
  have hj' : PolyRaw (fun x : ((α × ℕ) × ℕ) × ℕ => x.1.2) := PolyRaw.fst.comp PolyRaw.snd
  exact hc.pair ((raw_add (raw_scale 3 hj') hc).pair PolyRaw.snd)

private theorem raw_payload {α : Type} [BitstringEncoding α] {d x : α → ℕ}
    (hd : PolyRaw d) (hx : PolyRaw x) : PolyRaw fun s => payload (d s) (x s) :=
  raw_add (raw_scale 3 (raw_add hd (PolyRaw.const 3))) (raw_scale 3 hx)

private theorem raw_edgeTests {α : Type} [BitstringEncoding α]
    {d n : α → ℕ} {e : α → Edge} {j : α → ℕ} {t : α → Triple}
    (hd : PolyRaw d) (hn : PolyRaw n) (he : PolyRaw e) (hj : PolyRaw j) (ht : PolyRaw t) :
    PolyRaw fun x => edgeTests (d x) (n x) (e x) (j x) (t x) := by
  have h0 := ht.comp PolyRaw.fst
  have h1 := ht.comp (PolyRaw.snd.comp PolyRaw.fst)
  have h2 := ht.comp (PolyRaw.snd.comp PolyRaw.snd)
  have hz := raw_payload hd (raw_add (raw_add hn (raw_scale 3 hj)) h0)
  have hx := raw_payload hd (he.comp PolyRaw.fst)
  have hy := raw_payload hd (he.comp PolyRaw.snd)
  exact (hz.pair (h1.pair h2)).cons
    ((hx.pair (hz.pair h1)).cons ((hy.pair (hz.pair h2)).singleton))

open MetaMathlibExt.Complexity.NPComplete.BinaryCsp (BinaryCspInstance)

private def targetOfCsp (p : BinaryCspInstance) : BranchwidthInstance :=
  colorTarget p.1.length (p.2.map fun q => (q.1, q.2.1))

private theorem raw_targetOfCsp : PolyRaw targetOfCsp := by
  let n (p : BinaryCspInstance) := p.1.length
  let es (p : BinaryCspInstance) := p.2.map fun q => (q.1, q.2.1)
  let d (p : BinaryCspInstance) := n p + 3 * (es p).length
  let b (p : BinaryCspInstance) := budget (d p)
  have hn : PolyRaw n := PolyRaw.fst.comp PolyRaw.length
  have he : PolyRaw es :=
    PolyRaw.listMap PolyRaw.snd ((PolyRaw.snd.comp PolyRaw.fst).pair
      (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst)))
  have hd : PolyRaw d := raw_add hn (raw_scale 3 (he.comp PolyRaw.length))
  have hb : PolyRaw b := raw_add (raw_scale 2 hd) (PolyRaw.const 3)
  have hlen (p : BinaryCspInstance) : n p + (es p).length ≤ (bitEncode p).length := by
    have h1 := PolyRaw.length_le_encode_list p.1
    have h2 := PolyRaw.length_le_encode_list p.2
    simp only [n, es, List.length_map, PolyRaw.encode_prod, List.length_append, length_delimit]
    omega
  have hj : PolyRaw (fun p => List.range (d p + 3)) :=
    PolyRaw.range (raw_add hd (PolyRaw.const 3)) (Polynomial.C 3 * Polynomial.X + 3) (by
      intro p
      have := hlen p
      simp [d]
      omega)
  have hc : PolyRaw (fun p => List.range (3 * b p)) :=
    PolyRaw.range (raw_scale 3 hb) (Polynomial.C 18 * Polynomial.X + 9) (by
      intro p
      have := hlen p
      simp [b, budget, d]
      omega)
  have ht : PolyRaw (fun p => tests (n p) (es p)) := by
    unfold tests
    refine (raw_anchors hj hc).append (PolyRaw.listFlatMapIdx (f := fun p q =>
      palette.flatMap (edgeTests (d p) (n p) q.1 q.2)) he ?_)
    refine PolyRaw.listFlatMap (f := fun (p : BinaryCspInstance × (Edge × ℕ)) t =>
      edgeTests (d p.1) (n p.1) p.2.1 p.2.2 t) (PolyRaw.const palette) ?_
    have hp : PolyRaw (fun p : (BinaryCspInstance × (Edge × ℕ)) × Triple => p.1.1) :=
      PolyRaw.fst.comp PolyRaw.fst
    have hq : PolyRaw (fun p : (BinaryCspInstance × (Edge × ℕ)) × Triple => p.1.2) :=
      PolyRaw.fst.comp PolyRaw.snd
    exact raw_edgeTests (hp.comp hd) (hp.comp hn) (hq.comp PolyRaw.fst)
      (hq.comp PolyRaw.snd) PolyRaw.snd
  exact raw_gadget hb ht hc

private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := BinaryCspInstance) (reduceCsp (reduceCol x))).elim
    (0, [], 0) targetOfCsp)

private theorem poly_reduce : IsPolyTime reduce := by
  have hnat := polyDecodable_nat
  have hpair := polyDecodable_prod hnat hnat
  have hcanNat := polyCanonical_nat
  have hcanPair := polyCanonical_prod hcanNat hcanNat
  have hs : IsPolyTime (fun x : List Bool =>
      (bitDecode (α := BinaryCspInstance) x).elim (0, [], 0) targetOfCsp) :=
    raw_targetOfCsp.decodeElim
      (polyCanonical_prod (polyCanonical_list (polyCanonical_list hcanNat))
        (polyCanonical_list (polyCanonical_prod hcanNat
          (polyCanonical_prod hcanNat (polyCanonical_list hcanPair)))))
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list hnat))
        (polyDecodable_list (polyDecodable_prod hnat
          (polyDecodable_prod hnat (polyDecodable_list hpair))))) _
  exact ((isPolyTime_reduceCol.comp isPolyTime_reduceCsp).comp hs).comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

end PolynomialTime

/-- **SAT reduces to BRANCHWIDTH.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Seymour and Thomas (1994). -/
public theorem satDec_polyManyOneRed_branchwidth :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec branchwidthDec
    := by
  refine ⟨reduce, poly_reduce, fun x => ?_⟩
  have hsat := satDec_eq_col3Dec_reduceCol x
  obtain ⟨n, es, he, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [hsat, he, reduce, he, reduceCsp, decodeE_encodeE,
    MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode]
  simpa [targetOfCsp, cspOfGraph, List.map_map, Function.comp_def] using
    (colorTarget_correct hb).symm

end MetaMathlibExt.Complexity.NPComplete.Branchwidth
