/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport
public import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Quartets shared by two tripartitions

The shared count uses the same grouped pair at both tripartitions. It is the sum of six
terms, one for each permutation matching their parts. The sum of the internal vertex
weights of a species tree equals twice its weighted score across the gene trees.

Source: ATLAS roadmap, *Quartets shared by two tripartitions*, which credits S. Mirarab and
T. Warnow, *ASTRAL-II: coalescent-based species tree estimation with many hundreds of taxa and
thousands of genes*, Bioinformatics (2015), Eqs. 1–2 (not read; unverified).
-/

open Finset MathlibExt.Biology.Phylogenetics.UnrootedTreeCount

namespace Cslib.Bioinformatics.Phylogenetics.Splits

/-- The number of selections with occupancies `2, 1, 1` in any order from three disjoint
sets of sizes `a, b, c`. -/
public def matchedQuartetCount (a b c : ℕ) : ℕ :=
  a.choose 2 * b * c + a * b.choose 2 * c + a * b * c.choose 2

/-- Closed form for the matching term, including empty intersections. The subtraction
is on natural numbers and the identity clears the denominator `2`.

Source: ATLAS roadmap, *Quartets shared by two tripartitions*, Eq. 1. -/
public theorem matchedQuartetCount_eq (a b c : ℕ) :
    2 * matchedQuartetCount a b c = a * b * c * (a + b + c - 3) := by
  rcases a with _ | a
  · simp [matchedQuartetCount]
  rcases b with _ | b
  · simp [matchedQuartetCount]
  rcases c with _ | c
  · simp [matchedQuartetCount]
  have h (n : ℕ) : (n + 1).choose 2 * 2 = (n + 1) * n := by
    simpa using (Nat.add_one_mul_choose_eq n 1).symm
  rw [show a + 1 + (b + 1) + (c + 1) - 3 = a + b + c by omega]
  unfold matchedQuartetCount
  calc
    _ = ((a + 1).choose 2 * 2) * (b + 1) * (c + 1) +
        (a + 1) * ((b + 1).choose 2 * 2) * (c + 1) +
        (a + 1) * (b + 1) * ((c + 1).choose 2 * 2) := by ring
    _ = _ := by rw [h, h, h]; ring

variable {X : Type}

/-- Three numbered, nonempty parts, with each taxon in exactly one part. -/
public def IsTripartition (A : Fin 3 → Finset X) : Prop :=
  (∀ i, (A i).Nonempty) ∧ ∀ x, ∃! i, x ∈ A i

variable [DecidableEq X] {A B : Fin 3 → Finset X} {q p : Finset X}

/-- A tripartition induces the resolution `p | q \ p` at `p` when one part meets `q` in
exactly the pair `p` and each other part meets `q` in one taxon. -/
public def InducesAtPair (A : Fin 3 → Finset X) (q p : Finset X) : Prop :=
  ∃ d, q ∩ A d = p ∧ ∀ i, (q ∩ A i).card = if i = d then 2 else 1

open Classical in
/-- The number of four-taxon sets on which both tripartitions induce a quartet at the
same pair. Agreement only after interchanging the two sides does not count. -/
public noncomputable def sharedQuartetCount [Fintype X] (A B : Fin 3 → Finset X) : ℕ :=
  #{q ∈ quartets | ∃ p, InducesAtPair A q p ∧ InducesAtPair B q p}

private theorem inducesAtPair_unique {r : Finset X} (hp : InducesAtPair A q p)
    (hr : InducesAtPair A q r) : p = r := by
  obtain ⟨d, rfl, hd⟩ := hp
  obtain ⟨e, rfl, he⟩ := hr
  have : d = e := by simpa [hd] using he d
  rw [this]

private theorem inducesAtPair_card (hp : InducesAtPair A q p) : p ⊆ q ∧ p.card = 2 := by
  obtain ⟨d, rfl, hd⟩ := hp
  exact ⟨inter_subset_left, by simp [hd]⟩

/-- A tripartition grouping `p` cannot group the opposite side of the same resolution. -/
public theorem InducesAtPair.not_other (hp : InducesAtPair A q p) :
    ¬InducesAtPair A q (q \ p) := by
  intro h
  have h2 := (inducesAtPair_card hp).2
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < p.card by omega)
  exact (mem_sdiff.mp (show x ∈ q \ p by rw [← inducesAtPair_unique hp h]; exact hx)).2 hx

-- Match each trace in A to the part of B containing it. All three B parts are hit.
private theorem quartetChoice_match (hA : IsTripartition A) (hB : IsTripartition B)
    (ha : InducesAtPair A q p) (hb : InducesAtPair B q p) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i, q ∩ A i ⊆ B (σ i) := by
  obtain ⟨d, hd, hcard⟩ := ha
  obtain ⟨e, he, hsize⟩ := hb
  have hsub (i : Fin 3) : ∃ j, q ∩ A i ⊆ B j := by
    by_cases hi : i = d
    · exact ⟨e, by rw [hi, hd, ← he]; exact inter_subset_right⟩
    obtain ⟨x, hx⟩ := card_eq_one.mp (by simpa [hi] using hcard i)
    obtain ⟨j, hj, -⟩ := hB.2 x
    exact ⟨j, by rwa [hx, singleton_subset_iff]⟩
  choose f hf using hsub
  have hsurj : Function.Surjective f := by
    intro j
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (q ∩ B j).card by rw [hsize]; split <;> decide)
    obtain ⟨hxq, hxj⟩ := mem_inter.mp hx
    obtain ⟨i, hxi, -⟩ := hA.2 x
    exact ⟨i, (hB.2 x).unique (hf i (mem_inter.mpr ⟨hxq, hxi⟩)) hxj⟩
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨hsurj, rfl⟩), hf⟩

-- One block of choices for each matching and each possible doubled row.
private def quartetChoices (A B : Fin 3 → Finset X) (k : Equiv.Perm (Fin 3) × Fin 3) :
    Finset (Fin 3 → Finset X) :=
  Fintype.piFinset fun i => (A i ∩ B (k.1 i)).powersetCard (if i = k.2 then 2 else 1)

private theorem quartetChoice_spec {σ : Equiv.Perm (Fin 3)} {d : Fin 3}
    {s : Fin 3 → Finset X} (h : s ∈ quartetChoices A B (σ, d)) (i : Fin 3) :
    s i ⊆ A i ∩ B (σ i) ∧ (s i).card = if i = d then 2 else 1 :=
  mem_powersetCard.mp (Fintype.mem_piFinset.mp h i)

-- Reading the union back in either partition recovers the selected subsets.
private theorem quartetChoice_trace (hA : IsTripartition A) {s : Fin 3 → Finset X}
    {σ : Equiv.Perm (Fin 3)} (h : ∀ i, s i ⊆ A (σ i)) (i : Fin 3) :
    univ.biUnion s ∩ A (σ i) = s i := by
  ext x
  simp only [mem_inter, mem_biUnion, mem_univ, true_and]
  constructor
  · rintro ⟨⟨j, hj⟩, hx⟩
    exact σ.injective ((hA.2 x).unique (h j hj) hx) ▸ hj
  · exact fun hx => ⟨⟨i, hx⟩, h i hx⟩

variable [Fintype X]

private theorem quartetChoice_induces (hA : IsTripartition A) (hB : IsTripartition B)
    {σ : Equiv.Perm (Fin 3)} {d : Fin 3} {s : Fin 3 → Finset X}
    (h : s ∈ quartetChoices A B (σ, d)) :
    univ.biUnion s ∈ quartets ∧ InducesAtPair A (univ.biUnion s) (s d) ∧
      InducesAtPair B (univ.biUnion s) (s d) := by
  have ha (i) : s i ⊆ A i := (quartetChoice_spec h i).1.trans inter_subset_left
  have hb (i) : s i ⊆ B (σ i) := (quartetChoice_spec h i).1.trans inter_subset_right
  have ht (i) : univ.biUnion s ∩ A i = s i :=
    quartetChoice_trace hA (σ := Equiv.refl _) ha i
  have hu := quartetChoice_trace hB hb
  have hc (i) := (quartetChoice_spec h i).2
  refine ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ⟨d, ht d, ?_⟩, ⟨σ d, hu d, ?_⟩⟩
  · rw [card_biUnion, Fin.sum_univ_three, hc, hc, hc]
    · fin_cases d <;> decide
    · intro i _ j _ hij
      exact disjoint_left.mpr fun x hi hj => hij ((hA.2 x).unique (ha i hi) (ha j hj))
  · intro i
    rw [ht, hc]
  · intro j
    obtain ⟨i, rfl⟩ := σ.surjective j
    simp only [hu, hc, σ.injective.eq_iff]

/-- **Shared quartet formula** for two tripartitions of the same finite taxon set. For each
of the six matchings of the parts, apply the matching term to the three intersection sizes.
The sum counts four-taxon sets with the same grouped pair in both tripartitions.

Source: ATLAS roadmap, *Quartets shared by two tripartitions*, Eq. 1. -/
public theorem sharedQuartetCount_eq (hA : IsTripartition A) (hB : IsTripartition B) :
    sharedQuartetCount A B = ∑ σ : Equiv.Perm (Fin 3),
      matchedQuartetCount #(A 0 ∩ B (σ 0)) #(A 1 ∩ B (σ 1)) #(A 2 ∩ B (σ 2)) := by
  classical
  symm
  trans (univ.sigma (quartetChoices A B)).card
  · rw [card_sigma, Fintype.sum_prod_type]
    refine sum_congr rfl fun σ _ => ?_
    simp [quartetChoices, Fintype.card_piFinset, Fin.sum_univ_three, Fin.prod_univ_three,
      matchedQuartetCount]
  unfold sharedQuartetCount
  apply card_bij (fun z _ => univ.biUnion z.2)
  · rintro ⟨⟨σ, d⟩, s⟩ hs
    obtain ⟨hq, ha, hb⟩ := quartetChoice_induces hA hB (mem_sigma.mp hs).2
    exact mem_filter.mpr ⟨hq, s d, ha, hb⟩
  · rintro ⟨⟨σ, d⟩, s⟩ hs ⟨⟨τ, e⟩, t⟩ ht (heq : univ.biUnion s = univ.biUnion t)
    have hf := quartetChoice_spec (mem_sigma.mp hs).2
    have hg := quartetChoice_spec (mem_sigma.mp ht).2
    have hst : s = t := by
      funext i
      have hs' := quartetChoice_trace hA (s := s) (σ := Equiv.refl _)
        (fun j => (hf j).1.trans inter_subset_left) i
      rw [heq] at hs'
      exact hs'.symm.trans (quartetChoice_trace hA (σ := Equiv.refl _)
        (fun j => (hg j).1.trans inter_subset_left) i)
    subst t
    have hde : d = e := by simpa [(hf d).2] using (hg d).2
    have hστ : σ = τ := by
      apply Equiv.ext
      intro i
      obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (s i).card by rw [(hf i).2]; split <;> decide)
      exact (hB.2 x).unique (mem_inter.mp ((hf i).1 hx)).2 (mem_inter.mp ((hg i).1 hx)).2
    subst e τ
    rfl
  · intro q hq
    obtain ⟨-, p, ha, hb⟩ := mem_filter.mp hq
    obtain ⟨σ, hσ⟩ := quartetChoice_match hA hB ha hb
    obtain ⟨d, -, hd⟩ := ha
    refine ⟨⟨(σ, d), fun i => q ∩ A i⟩, mem_sigma.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · exact Fintype.mem_piFinset.mpr fun i =>
        mem_powersetCard.mpr ⟨subset_inter inter_subset_right (hσ i), hd i⟩
    · ext x
      simp only [mem_biUnion, mem_univ, true_and, mem_inter]
      exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => (hA.2 x).exists.imp fun _ hi => ⟨hx, hi⟩⟩

/-! ## The three branches at a vertex -/

local notation "Nodes" T:arg =>
  {v : UnrootedBinaryTree.V T // SimpleGraph.degree (UnrootedBinaryTree.G T) v = 3}

variable (T : UnrootedBinaryTree X)

section

omit [DecidableEq X]

private noncomputable def nodeDirections (v : Nodes T) : Fin 3 ≃ T.G.neighborSet v :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, SimpleGraph.card_neighborSet_eq_degree, v.2])

/-- The three parts at an internal vertex of an unrooted binary tree, in an arbitrary
order: each part consists of the taxa closer to one of its neighbours than to the vertex. -/
public noncomputable def nodeTripartition (v : Nodes T) (i : Fin 3) : Finset X :=
  edgeSide T v (nodeDirections T v i)

private theorem nodeTripartition_mem (v : Nodes T) (i : Fin 3) (x : X) :
    x ∈ nodeTripartition T v i ↔
      T.G.dist (T.label x) (nodeDirections T v i) < T.G.dist (T.label x) v := by
  simp [nodeTripartition, edgeSide]

private theorem nodeTripartition_edge (v : Nodes T) {u : T.V} (hu : T.G.Adj v u) :
    ∃ i, nodeTripartition T v i = edgeSide T v u := by
  obtain ⟨i, hi⟩ := (nodeDirections T v).surjective ⟨u, hu⟩
  exact ⟨i, by rw [nodeTripartition, hi]⟩

private theorem quartet_edge_nonempty {u v : T.V} (h : T.G.Adj v u) :
    (edgeSide T v u).Nonempty := by
  -- Look at the split from a leaf. Its side is either a nonempty cluster or contains the leaf.
  classical
  let _ : Nontrivial T.V := ⟨v, u, h.ne⟩
  obtain ⟨w, hw⟩ := T.isTree.exists_vert_degree_one_of_nontrivial
  let a := T.label.symm ⟨w, hw⟩
  have he : edgeSide T v u ∈ splitSet T a := by
    rw [splitSet_eq_edgeSplits]
    exact mem_image.mpr ⟨(v, u), mem_filter.mpr ⟨by simp, h⟩, rfl⟩
  rcases mem_union.mp he with hc | hc
  · exact ((isBinaryHierarchy_clusterSet T a).2.1 _ hc).1
  obtain ⟨C, hC, hEq⟩ := mem_image.mp hc
  exact ⟨a, by rw [← hEq]; exact mem_compl.mpr (notMem_of_mem_clusterSet T a hC)⟩

/-- At every internal vertex the three branches give nonempty, disjoint parts covering the
entire taxon set. -/
public theorem isTripartition_nodeTripartition (v : Nodes T) :
    IsTripartition (nodeTripartition T v) := by
  refine ⟨fun i => quartet_edge_nonempty T (nodeDirections T v i).2, fun x => ?_⟩
  have hv : v.val ≠ T.label x := by
    intro h
    have := v.2
    rw [h, (T.label x).2] at this
    contradiction
  obtain ⟨u, hu, hd⟩ := SimpleGraph.exists_parent T.isTree.connected hv
  obtain ⟨i, hi⟩ := (nodeDirections T v).surjective ⟨u, hu⟩
  refine ⟨i, (nodeTripartition_mem T v i x).mpr (by rw [hi]; exact hd ▸ Nat.lt_succ_self _), ?_⟩
  intro j hj
  rw [nodeTripartition_mem] at hj
  let w := (nodeDirections T v j).val
  have hw : T.G.Adj v w := (nodeDirections T v j).2
  apply (nodeDirections T v).injective
  rw [hi]
  apply Subtype.ext
  change w = u
  by_contra hne
  have hpos := T.isTree.connected.pos_dist_of_ne hne
  have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr hw.symm
  have h2 := T.isTree.dist_eq_dist_add_one_of_adj w hu
  have hcross := dist_add_dist_of_cross T.isTree hu
    (show T.G.dist w u = T.G.dist w v + 1 by omega) hd.symm
  have e : T.G.dist u (T.label x) = T.G.dist (T.label x) u := SimpleGraph.dist_comm
  have e' : T.G.dist w (T.label x) = T.G.dist (T.label x) w := SimpleGraph.dist_comm
  change T.G.dist (T.label x) w < _ at hj
  omega

-- From either of two vertices, every leaf outside the direction of the other vertex
-- is strictly closer to the first vertex.
private theorem nodeTripartition_toward (v w : Nodes T) (h : v ≠ w) :
    ∃ i, ∀ x, x ∉ nodeTripartition T v i → T.G.dist (T.label x) v < T.G.dist (T.label x) w := by
  have hne : v.val ≠ w.val := fun e => h (Subtype.ext e)
  obtain ⟨u, hu, hd⟩ := SimpleGraph.exists_parent T.isTree.connected hne
  obtain ⟨i, hi⟩ := nodeTripartition_edge T v hu
  refine ⟨i, fun x hx => ?_⟩
  simp [hi, edgeSide] at hx
  have hstep := T.isTree.dist_eq_dist_add_one_of_adj (T.label x) hu
  have hcross := dist_add_dist_of_cross T.isTree hu.symm hd.symm
    (show T.G.dist (T.label x) u = T.G.dist (T.label x) v + 1 by omega)
  have e : T.G.dist v (T.label x) = T.G.dist (T.label x) v := SimpleGraph.dist_comm
  have e' : T.G.dist w (T.label x) = T.G.dist (T.label x) w := SimpleGraph.dist_comm
  omega

private theorem nodeTripartition_cover {v w : Nodes T} (h : v ≠ w) :
    ∃ i j, ∀ x, x ∈ nodeTripartition T v i ∨ x ∈ nodeTripartition T w j := by
  obtain ⟨i, hi⟩ := nodeTripartition_toward T v w h
  obtain ⟨j, hj⟩ := nodeTripartition_toward T w v h.symm
  exact ⟨i, j, fun x => or_iff_not_imp_left.mpr fun hx =>
    Classical.byContradiction fun hy => (hi x hx).not_ge (hj x hy).le⟩

end

/-- The unordered set of three parts identifies an internal vertex within its tree. -/
public theorem nodeTripartition_injective :
    Function.Injective (fun v => univ.image (nodeTripartition T v)) := by
  intro v w heq
  dsimp only at heq
  by_contra h
  obtain ⟨i, j, hc⟩ := nodeTripartition_cover T h
  obtain ⟨k, _, hk⟩ := mem_image.mp (show nodeTripartition T w j ∈
      univ.image (nodeTripartition T v) by rw [heq]; exact mem_image_of_mem _ (mem_univ _))
  obtain ⟨l, hli, hlk⟩ : ∃ l : Fin 3, l ≠ i ∧ l ≠ k := by fin_cases i <;> fin_cases k <;> decide
  have hA := isTripartition_nodeTripartition T v
  obtain ⟨x, hx⟩ := hA.1 l
  rcases hc x with hi | hj
  · exact hli ((hA.2 x).unique hx hi)
  · exact hlk ((hA.2 x).unique hx (hk.symm ▸ hj))

/-- A pair grouped at a vertex specifies the quartet induced by the tree. -/
public theorem nodeTripartition_induces {v : Nodes T}
    (h : InducesAtPair (nodeTripartition T v) q p) :
    Induces T q {p, q \ p} := by
  obtain ⟨d, rfl, -⟩ := h
  refine ⟨nodeTripartition T v d, ?_, mem_insert_self _ _⟩
  exact mem_image.mpr ⟨(v, nodeDirections T v d),
    mem_filter.mpr ⟨by simp, (nodeDirections T v d).2⟩, rfl⟩

private theorem unique_inducing_node (hq : q ∈ quartets) {v w : Nodes T}
    (hv : InducesAtPair (nodeTripartition T v) q p)
    (hw : InducesAtPair (nodeTripartition T w) q p) : v = w := by
  by_contra hne
  obtain ⟨i, j, hc⟩ := nodeTripartition_cover T hne
  have hq4 := (mem_powersetCard.mp hq).2
  have hle : q ⊆ (q ∩ nodeTripartition T v i) ∪ (q ∩ nodeTripartition T w j) := by
    intro x hx
    exact mem_union.mpr ((hc x).imp (fun hi => mem_inter.mpr ⟨hx, hi⟩)
      (fun hj => mem_inter.mpr ⟨hx, hj⟩))
  have hsum := (card_le_card hle).trans (card_union_le _ _)
  obtain ⟨d, hd, hs⟩ := hv
  obtain ⟨e, he, ht⟩ := hw
  rw [hs, ht] at hsum
  have hid : i = d := by split_ifs at hsum <;> omega
  have hje : j = e := by split_ifs at hsum <;> omega
  rw [hid, hje, hd, he, union_idempotent] at hle
  have := card_le_card hle
  have hp : p.card = 2 := by simp [← hd, hs]
  omega

private theorem quartet_edge_reverse {v u : T.V} (h : T.G.Adj v u) (q : Finset X) :
    q ∩ edgeSide T u v = q \ (q ∩ edgeSide T v u) := by
  rw [← compl_edgeSide T h]
  ext x
  simp

private theorem quartet_edge_internal {v u : T.V} (h : T.G.Adj v u)
    (hc : (q ∩ edgeSide T u v).card = 2) : T.G.degree v = 3 := by
  apply T.degree_eq_three
  intro hv
  -- If v is a leaf, every taxon other than its label is in the direction of u.
  rw [← SimpleGraph.card_neighborFinset_eq_degree, card_eq_one] at hv
  obtain ⟨w, hw⟩ := hv
  have hneigh {z : T.V} (hz : T.G.Adj v z) : z = w := by
    simpa [hw] using (T.G.mem_neighborFinset v z).mpr hz
  have hlabel (x) (hx : x ∈ q ∩ edgeSide T u v) : v = T.label x := by
    by_contra hne
    obtain ⟨z, hz, hd⟩ := SimpleGraph.exists_parent T.isTree.connected hne
    rw [(hneigh hz).trans (hneigh h).symm] at hd
    have hlt := (mem_filter.mp (mem_inter.mp hx).2).2
    omega
  obtain ⟨x, y, hxy, he⟩ := card_eq_two.mp hc
  exact hxy (T.label.injective (Subtype.ext ((hlabel x (by simp [he])).symm.trans
    (hlabel y (by simp [he])))))

private theorem quartet_edge_exists (hp : p ⊆ q) (ht : Induces T q {p, q \ p}) :
    ∃ v u, T.G.Adj v u ∧ q ∩ edgeSide T v u = p := by
  obtain ⟨_, he, hmem⟩ := ht
  obtain ⟨⟨v, u⟩, hvu, rfl⟩ := mem_image.mp he
  have h : T.G.Adj v u := (mem_filter.mp hvu).2
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with hl | hr
  · exact ⟨v, u, h, hl⟩
  · refine ⟨u, v, h.symm, ?_⟩
    rw [quartet_edge_reverse T h, hr, Finset.sdiff_sdiff_eq_self hp]

omit [Fintype X] in
private theorem quartet_trace_partition (hA : IsTripartition A) (q : Finset X) :
    ∑ i, (q ∩ A i).card = q.card := by
  rw [← card_biUnion]
  · congr 1
    ext x
    simp only [mem_biUnion, mem_univ, true_and, mem_inter]
    exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => (hA.2 x).exists.imp fun _ hi => ⟨hx, hi⟩⟩
  · intro i _ j _ hij
    exact disjoint_left.mpr fun x hi hj =>
      hij ((hA.2 x).unique (mem_inter.mp hi).2 (mem_inter.mp hj).2)

/-- For each side `p` of a resolution induced by the tree, exactly one internal vertex
induces it at `p`. -/
public theorem nodeTripartition_existsUnique (hq : q ∈ quartets) (hp : p ∈ q.powersetCard 2)
    (ht : Induces T q {p, q \ p}) : ∃! v, InducesAtPair (nodeTripartition T v) q p := by
  classical
  obtain ⟨hsub, hp2⟩ := mem_powersetCard.mp hp
  have hq4 := (mem_powersetCard.mp hq).2
  have hother : (q \ p).card = 2 := by rw [card_sdiff_of_subset hsub, hq4, hp2]
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < p.card by omega)
  -- Take the endpoint farthest from a among edges with the chosen oriented trace.
  let V := univ.filter fun v => ∃ u, T.G.Adj v u ∧ q ∩ edgeSide T v u = p
  obtain ⟨z, hz⟩ := quartet_edge_exists T hsub ht
  obtain ⟨v, hv, hmax⟩ := exists_max_image V (T.G.dist (T.label a))
    ⟨z, mem_filter.mpr ⟨mem_univ _, hz⟩⟩
  obtain ⟨u, hu, he⟩ := (mem_filter.mp hv).2
  let w : Nodes T := ⟨v, quartet_edge_internal T (q := q) hu
    (by rw [quartet_edge_reverse T hu, he, hother])⟩
  obtain ⟨d, hd⟩ := nodeTripartition_edge T w hu
  have hA := isTripartition_nodeTripartition T w
  have hd' : q ∩ nodeTripartition T w d = p := by rw [hd]; exact he
  have hsmall (i : Fin 3) (hi : i ≠ d) : (q ∩ nodeTripartition T w i).card ≤ 1 := by
    have hs : q ∩ nodeTripartition T w i ⊆ q \ p := by
      intro x hx
      obtain ⟨hxq, hxi⟩ := mem_inter.mp hx
      exact mem_sdiff.mpr ⟨hxq, fun hxp =>
        hi ((hA.2 x).unique hxi (mem_inter.mp (hd'.symm ▸ hxp)).2)⟩
    by_contra hlarge
    have heq := eq_of_subset_of_card_le hs (by omega)
    let b := (nodeDirections T w i).val
    have hb : T.G.Adj v b := (nodeDirections T w i).2
    have hrev : q ∩ edgeSide T b v = p := by
      rw [quartet_edge_reverse T hb, show q ∩ edgeSide T v b = q \ p from heq,
        Finset.sdiff_sdiff_eq_self hsub]
    have hdist := hmax b (mem_filter.mpr ⟨mem_univ _, v, hb.symm, hrev⟩)
    have hlt := (mem_filter.mp (mem_inter.mp (show a ∈ q ∩ edgeSide T b v by rwa [hrev])).2).2
    exact hlt.not_ge hdist
  have hbound (i) : (q ∩ nodeTripartition T w i).card ≤ if i = d then 2 else 1 := by
    split
    · next h => rw [h, hd', hp2]
    · next h => exact hsmall i h
  have hc (i) : (q ∩ nodeTripartition T w i).card = if i = d then 2 else 1 := by
    by_contra hne
    have hlt := sum_lt_sum (s := univ) (fun j _ => hbound j)
      ⟨i, mem_univ _, lt_of_le_of_ne (hbound i) hne⟩
    have heq : (∑ j : Fin 3, if j = d then 2 else 1 : ℕ) = 4 := by
      rw [Fin.sum_univ_three]
      fin_cases d <;> decide
    rw [quartet_trace_partition hA, hq4, heq] at hlt
    exact (lt_irrefl _ hlt)
  have hw : InducesAtPair (nodeTripartition T w) q p := ⟨d, hd', hc⟩
  exact ⟨w, hw, fun w' hw' => unique_inducing_node T hq hw' hw⟩

/-! ## Scores for a family of gene trees -/

variable {k : ℕ} (G : Fin k → UnrootedBinaryTree X) (S : UnrootedBinaryTree X)

/-- Weight of a tripartition: sum its shared counts against the internal vertices of every
binary gene tree, with a separate summand at each locus even for repeated topologies.

Source: ATLAS roadmap, *Quartets shared by two tripartitions*, Eq. 2. -/
public noncomputable def tripartitionWeight (A : Fin 3 → Finset X) : ℕ :=
  ∑ i, ∑ v : Nodes (G i), sharedQuartetCount A (nodeTripartition (G i) v)

open Classical in
/-- Number of pairs of a locus and a four-taxon set for which the gene tree and the
candidate species tree induce the same quartet resolution. -/
public noncomputable def weightedQuartetScore : ℕ :=
  #{z ∈ (univ : Finset (Fin k)) ×ˢ quartets | ∃ ρ ∈ resolutions z.2,
    Induces S z.2 ρ ∧ Induces (G z.1) z.2 ρ}

open Classical in
/-- Fraction of loci whose gene tree induces `ρ` on `q`, with value zero for no loci. -/
public noncomputable def quartetFrequency (q : Finset X) (ρ : Finset (Finset X)) : ℝ :=
  (#{i | Induces (G i) q ρ} : ℝ) / k

private theorem quartetAgreement_iff {ρ : Finset (Finset X)} (hq : q ∈ quartets)
    (hr : ρ ∈ resolutions q) (hs : Induces S q ρ) :
    (∃ r ∈ resolutions q, Induces S q r ∧ Induces T q r) ↔ Induces T q ρ := by
  constructor
  · rintro ⟨r, hr', hs', ht⟩
    rwa [← induces_unique S hq hr' hr hs' hs]
  · exact fun ht => ⟨ρ, hr, hs, ht⟩

/-- The weighted score is the number of loci times the total quartet support evaluated
at the gene-tree resolution frequencies. This also holds for an empty family. -/
public theorem weightedQuartetScore_eq_quartetScore :
    (weightedQuartetScore G S : ℝ) = k * quartetScore (quartetFrequency G) S := by
  classical
  rw [weightedQuartetScore, natCast_card_filter, sum_product_right, quartetScore, mul_sum]
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨ρ, hr, hs⟩ := exists_induces S hq
  rw [sum_eq_single_of_mem ρ (mem_filter.mpr ⟨hr, hs⟩)]
  · simp only [quartetAgreement_iff _ S hq hr hs, sum_boole, quartetFrequency]
    by_cases hk : k = 0
    · subst k
      simp
    · exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk)).symm
  · intro r h ne
    exact (ne (induces_unique S hq (mem_filter.mp h).1 hr (mem_filter.mp h).2 hs)).elim

private theorem quartet_side_spec {ρ : Finset (Finset X)} (hq : q ∈ quartets)
    (hr : ρ ∈ resolutions q) : ρ.card = 2 ∧
      ∀ p ∈ ρ, p ∈ q.powersetCard 2 ∧ ρ = {p, q \ p} := by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hr
  obtain ⟨hsub, h2⟩ := mem_powersetCard.mp ha
  have h4 := (mem_powersetCard.mp hq).2
  have hne : a ≠ q \ a := by
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < a.card by omega)
    exact fun he => (mem_sdiff.mp (he ▸ hx : x ∈ q \ a)).2 hx
  refine ⟨card_pair hne, fun p hp => ?_⟩
  rcases mem_insert.mp hp with rfl | hp
  · exact ⟨ha, rfl⟩
  · rw [mem_singleton.mp hp, Finset.sdiff_sdiff_eq_self hsub]
    exact ⟨mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset hsub, h4, h2]⟩,
      pair_comm _ _⟩

-- Map a contributing pair of vertices to their common grouped pair. The inverse takes
-- the unique inducing vertex on each tree for that side of the species resolution.
open Classical in
/-- For a four-taxon set, precisely two pairs of internal vertices induce the quartet
at the same pair of taxa if the trees agree on the resolution, and none if they disagree. -/
public theorem card_shared_nodes (hq : q ∈ quartets) :
    #{z : Nodes S × Nodes T | ∃ p, InducesAtPair (nodeTripartition S z.1) q p ∧
      InducesAtPair (nodeTripartition T z.2) q p} =
      2 * if ∃ r ∈ resolutions q, Induces S q r ∧ Induces T q r then 1 else 0 := by
  obtain ⟨ρ, hr, hs⟩ := exists_induces S hq
  have hspec := quartet_side_spec hq hr
  trans #{p ∈ ρ | Induces T q ρ}
  · let P (z : Nodes S × Nodes T) (p : Finset X) :=
      InducesAtPair (nodeTripartition S z.1) q p ∧ InducesAtPair (nodeTripartition T z.2) q p
    let s := univ.filter fun z => ∃ p, P z p
    have hw (z) (hz : z ∈ s) : ∃ p, P z p := (mem_filter.mp hz).2
    let f (z) (hz : z ∈ s) := (hw z hz).choose
    have hf (z) (hz : z ∈ s) : P z (f z hz) := (hw z hz).choose_spec
    refine card_bij f ?_ ?_ ?_
    · intro z hz
      obtain ⟨ha, hb⟩ := hf z hz
      have hmem : {f z hz, q \ f z hz} ∈ resolutions q :=
        mem_image.mpr ⟨_, mem_powersetCard.mpr (inducesAtPair_card ha), rfl⟩
      have he := induces_unique S hq hr hmem hs (nodeTripartition_induces S ha)
      exact mem_filter.mpr ⟨by rw [he]; exact mem_insert_self _ _,
        by rw [he]; exact nodeTripartition_induces T hb⟩
    · intro z hz y hy he
      have h := hf z hz
      rw [he] at h
      exact Prod.ext (unique_inducing_node S hq h.1 (hf y hy).1)
        (unique_inducing_node T hq h.2 (hf y hy).2)
    · intro p hp
      obtain ⟨hpρ, ht⟩ := mem_filter.mp hp
      obtain ⟨h2, he⟩ := hspec.2 p hpρ
      rw [he] at hs ht
      obtain ⟨v, hv, -⟩ := nodeTripartition_existsUnique S hq h2 hs
      obtain ⟨w, hw', -⟩ := nodeTripartition_existsUnique T hq h2 ht
      have hm : (v, w) ∈ s := mem_filter.mpr ⟨mem_univ _, p, hv, hw'⟩
      exact ⟨(v, w), hm, inducesAtPair_unique (hf _ hm).1 hv⟩
  · by_cases ht : Induces T q ρ <;> simp [quartetAgreement_iff T S hq hr hs, ht, hspec.1]

/-- **Tripartition weight identity.** The sum of the weights over all internal vertices of
the species tree is twice the weighted quartet score, for any number of loci.

Source: ATLAS roadmap, *Quartets shared by two tripartitions*, following Eq. 2. -/
public theorem sum_tripartitionWeight :
    ∑ v : Nodes S, tripartitionWeight G (nodeTripartition S v) = 2 * weightedQuartetScore G S := by
  classical
  rw [weightedQuartetScore, card_filter, sum_product, mul_sum]
  unfold tripartitionWeight
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← Fintype.sum_prod_type', mul_sum]
  simp only [sharedQuartetCount, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  rw [← card_filter]
  exact card_shared_nodes (G i) S hq

end Cslib.Bioinformatics.Phylogenetics.Splits
