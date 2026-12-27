/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Phylogenetics.TreeBridge
public import Domains.Biology.ComputationalBiology.NoCommonMechanismParsimonyIsGreatestCharProbUnrooted
public import Mathlib.Data.Nat.Dist
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Maximum parsimony distance on phylogenetic split systems

The tree topology retains the unrooted edge splits, including pendant splits. Resolutions
need not be binary. For rooted trees this is a metric only after forgetting the root.

Page credit: M. Fischer and S. Kelk, *On the Maximum Parsimony distance between phylogenetic
trees*, arXiv:1402.1553 (2014), §3 (not read; unverified). The split formulation and its
comparison with graph character length are derived here.
-/

public section

namespace Phylogenetics.ParsimonySplits

open Finset Cslib.Bioinformatics.Phylogenetics.Splits
open Cslib.Bioinformatics.Phylogenetics.NeighborJoining
open Cslib.Bioinformatics.Phylogenetics.TreeBridge
open WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted

/-- Unrooted phylogenetic topologies on finite taxa `X`, represented by pairwise compatible
split sides. Both orientations and every singleton are present. The two constant sides (empty
and full) are included by convention. Equality ignores root position and edge subdivisions. -/
abbrev ParsimonyTopology (X : Type) [Fintype X] [DecidableEq X] :=
  {F : Finset (Finset X) // ∅ ∈ F ∧ (∀ x : X, {x} ∈ F) ∧ (∀ A ∈ F, Aᶜ ∈ F) ∧
    ∀ A ∈ F, ∀ B ∈ F, Compatible A B}

variable {X S : Type} [Fintype X] [DecidableEq X]

/-- The split parsimony score of a character `f` on a finite taxon set is the smallest number
of displayed split sides needed to separate every pair of taxa in different states. -/
noncomputable def splitParsimony (T : ParsimonyTopology X) (f : X → S) : ℕ :=
  sInf {k | ∃ D ⊆ T.val, (∀ x y, (∀ A ∈ D, x ∈ A ↔ y ∈ A) → f x = f y) ∧ D.card = k}

private theorem exists_best_splitCover (T : ParsimonyTopology X) (f : X → S) :
    ∃ D ⊆ T.val, (∀ x y, (∀ A ∈ D, x ∈ A ↔ y ∈ A) → f x = f y) ∧
      D.card = splitParsimony T f := by
  refine Nat.sInf_mem (s := {k | ∃ D ⊆ T.val,
    (∀ x y, (∀ A ∈ D, x ∈ A ↔ y ∈ A) → f x = f y) ∧ D.card = k}) ?_
  refine ⟨T.val.card, T.val, Subset.rfl, ?_, rfl⟩
  intro x y h
  exact congrArg f (mem_singleton.mp ((h {x} (T.property.2.1 x)).mp (mem_singleton_self x))).symm

private lemma score_le_of_cover {T : ParsimonyTopology X} {f : X → S} {D : Finset (Finset X)}
    (hd : D ⊆ T.val) (hf : ∀ x y, (∀ A ∈ D, x ∈ A ↔ y ∈ A) → f x = f y) :
    splitParsimony T f ≤ D.card :=
  csInf_le' ⟨D, hd, hf, rfl⟩

/-- A character on a finite taxon set has score at most `k` exactly when at most `k` displayed
split sides distinguish all pairs of taxa in different states. -/
theorem splitParsimony_le_iff (T : ParsimonyTopology X) (f : X → S) (k : ℕ) :
    splitParsimony T f ≤ k ↔ ∃ D ⊆ T.val, D.card ≤ k ∧
      ∀ x y, (∀ A ∈ D, x ∈ A ↔ y ∈ A) → f x = f y := by
  constructor
  · intro h
    obtain ⟨D, hd, hf, hc⟩ := exists_best_splitCover T f
    exact ⟨D, hd, hc.trans_le h, hf⟩
  · rintro ⟨D, hd, hc, hf⟩
    exact (score_le_of_cover hd hf).trans hc

section Graph

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {ι : X → V}

private lemma memTreeSide {A : Finset X} : A ∈ sideSplits G ι ↔
    ∃ u v, G.Adj u v ∧ side G ι u v = A := by
  simp [sideSplits]

/-- The topology of a finite tree with distinct taxa placed at leaves. The root, if any, is
not retained. Unlabelled vertices of arbitrary degree are allowed. -/
noncomputable def ofPhyloGraph (hG : G.IsTree) (hi : Function.Injective ι)
    (hl : ∀ x, G.degree (ι x) = 1) : ParsimonyTopology X := by
  classical
  refine ⟨insert ∅ (insert univ (sideSplits G ι)), by simp, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨v, hv, hu⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp (hl x)
    refine mem_insert_of_mem (mem_insert_of_mem (memTreeSide.mpr ⟨ι x, v, hv, ?_⟩))
    ext y
    simp only [side, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨p⟩
      by_contra hy
      obtain ⟨w, hw, -, -⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne
        (fun he => hy (hi he.symm)) p.reverse
      obtain ⟨hadj, hne⟩ := SimpleGraph.deleteEdges_adj.mp hw
      exact hne (by rw [hu w hadj]; rfl)
    · rintro rfl
      exact .rfl
  · intro A hA
    simp only [mem_insert] at hA ⊢
    rcases hA with rfl | rfl | hA
    · simp
    · simp
    obtain ⟨u, v, huv, rfl⟩ := memTreeSide.mp hA
    exact Or.inr (Or.inr (memTreeSide.mpr ⟨v, u, huv.symm, side_swap hG huv⟩))
  · intro A hA B hB
    simp only [mem_insert] at hA hB
    rcases hA with rfl | rfl | hA <;> rcases hB with rfl | rfl | hB <;>
      try solve | simp [Compatible]
    obtain ⟨u, v, huv, rfl⟩ := memTreeSide.mp hA
    obtain ⟨a, b, hab, rfl⟩ := memTreeSide.mp hB
    have hc := side_compat (ι := ι) hG huv hab
    rw [side_swap hG huv, side_swap hG hab, ← compl_eq_univ_sdiff, ← compl_eq_univ_sdiff] at hc
    rcases hc with h | h | h | h
    · exact Or.inr (Or.inr (Or.inr (disjoint_compl_right_iff.mpr h)))
    · exact Or.inr (Or.inr (Or.inl (le_compl_iff_disjoint_right.mp h)))
    · exact Or.inr (Or.inl (disjoint_compl_right_iff.mpr h))
    · exact Or.inl (le_compl_iff_disjoint_right.mp h)

/-- The split sides of a finite tree with distinct leaf placements are precisely the two
constant sides and the taxon sets on the two sides of its edges. -/
theorem mem_ofPhyloGraph (hG : G.IsTree) (hi : Function.Injective ι)
    (hl : ∀ x, G.degree (ι x) = 1) (A : Finset X) :
    A ∈ (ofPhyloGraph hG hi hl).val ↔ A = ∅ ∨ A = univ ∨ ∃ u v, G.Adj u v ∧ side G ι u v = A := by
  simp only [ofPhyloGraph, mem_insert, memTreeSide]

/-- Unrooted split topology of a rooted phylogenetic tree on finite taxa. -/
noncomputable def ofRootedPhyloTree (T : RootedPhyloTree X) : ParsimonyTopology X :=
  ofPhyloGraph T.isTree T.label_injective T.degree_label

/-- Split topology of an unrooted phylogenetic tree on finite taxa. -/
noncomputable def ofUnrootedPhyloTree (T : UnrootedPhyloTree X) : ParsimonyTopology X :=
  ofPhyloGraph T.isTree T.label_injective (fun x => (T.degree_eq_one_iff _).mpr ⟨x, rfl⟩)

open Classical in
private lemma changeNumber_eq_filter (σ : V → S) :
    changeNumber G σ = (G.edgeFinset.filter (Changed σ)).card := by
  classical
  unfold changeNumber
  congr 1
  ext
  simp

-- Extend the vector of split memberships to vertices, then read the state from that vector.
private lemma extension_of_splitCover [Nonempty S] (hG : G.IsTree) {D : Finset (Finset X)}
    (hd : D ⊆ insert ∅ (insert univ (sideSplits G ι))) {f : X → S}
    (hf : ∀ x y, (∀ A ∈ D, x ∈ A ↔ y ∈ A) → f x = f y) :
    charLength G ι f ≤ D.card := by
  classical
  obtain ⟨v₀⟩ := hG.connected.nonempty
  have h : ∀ A : D, ∃ (e : Sym2 V) (p : V → Prop), (∀ x, p (ι x) ↔ x ∈ A.val) ∧
      ∀ u v, G.Adj u v → s(u, v) ≠ e → (p u ↔ p v) := by
    rintro ⟨A, ha⟩
    have ham := hd ha
    simp only [mem_insert] at ham
    rcases ham with rfl | rfl | ham
    · exact ⟨s(v₀, v₀), fun _ => False, by simp⟩
    · exact ⟨s(v₀, v₀), fun _ => True, by simp⟩
    obtain ⟨a, b, -, rfl⟩ := memTreeSide.mp ham
    refine ⟨s(a, b), fun v => (G.deleteEdges {s(a, b)}).Reachable v a, by simp [side], ?_⟩
    intro u v huv hne
    have hr : (G.deleteEdges {s(a, b)}).Adj u v := by simp [huv, hne]
    exact ⟨hr.symm.reachable.trans, hr.reachable.trans⟩
  choose e p hp he using h
  let q : V → D → Prop := fun v A => p A v
  have hq : f.FactorsThrough (q ∘ ι) := by
    intro x y hxy
    apply hf x y
    intro A hA
    rw [← hp ⟨A, hA⟩ x, ← hp ⟨A, hA⟩ y]
    exact Iff.of_eq (congrFun hxy ⟨A, hA⟩)
  let g := Function.extend (q ∘ ι) f (fun _ => Classical.ofNonempty)
  have hg : IsExtension ι f (g ∘ q) := fun x => hq.extend_apply (fun _ => Classical.ofNonempty) x
  refine le_trans (csInf_le' ⟨g ∘ q, hg, rfl⟩ : charLength G ι f ≤ changeNumber G (g ∘ q)) ?_
  rw [changeNumber_eq_filter]
  have hsub : G.edgeFinset.filter (Changed (g ∘ q)) ⊆ univ.image e := by
    intro z hz
    induction z using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨huv, hne⟩ := mem_filter.mp hz
      by_contra hnot
      apply hne
      apply congrArg g
      funext A
      exact propext (he A u v (SimpleGraph.mem_edgeFinset.mp huv)
        (fun heq => hnot (mem_image.mpr ⟨A, mem_univ _, heq.symm⟩)))
  exact (card_le_card hsub).trans (card_image_le.trans (by simp))

-- Each edge changing state contributes one side. A path avoiding every such cut is constant.
private lemma splitCover_of_extension (hG : G.IsTree) (hi : Function.Injective ι)
    (hl : ∀ x, G.degree (ι x) = 1) {f : X → S} {σ : V → S} (hσ : IsExtension ι f σ) :
    splitParsimony (ofPhyloGraph hG hi hl) f ≤ changeNumber G σ := by
  classical
  let E := G.edgeFinset.filter (Changed σ)
  let cut : Sym2 V → Finset X := fun e => side G ι e.out.1 e.out.2
  have adj (e : Sym2 V) (he : e ∈ E) : G.Adj e.out.1 e.out.2 := by
    change s(e.out.1, e.out.2) ∈ G.edgeSet
    rw [Sym2.mk_fst_out_snd_out]
    exact SimpleGraph.mem_edgeFinset.mp (mem_filter.mp he).1
  rw [changeNumber_eq_filter]
  refine le_trans (score_le_of_cover (D := E.image cut) ?_ ?_) card_image_le
  · intro A hA
    obtain ⟨e, he, rfl⟩ := mem_image.mp hA
    exact mem_insert_of_mem (mem_insert_of_mem (memTreeSide.mpr ⟨_, _, adj e he, rfl⟩))
  intro x y hxy
  rw [← hσ, ← hσ]
  obtain ⟨w⟩ := hG.connected (ι x) (ι y)
  by_contra hne
  obtain ⟨d, hd, hx, hy⟩ := w.bypass.exists_boundary_dart {v | σ v = σ (ι x)} rfl (Ne.symm hne)
  have he : d.edge ∈ E := mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr d.adj,
    fun h => hy (h.symm.trans hx)⟩
  have hs := hxy _ (mem_image_of_mem cut he)
  obtain ⟨a, b, hab, heq, hs'⟩ : ∃ a b, G.Adj a b ∧ s(a, b) = d.edge ∧
      (x ∈ side G ι a b ↔ y ∈ side G ι a b) :=
    ⟨_, _, adj _ he, Sym2.mk_fst_out_snd_out _, hs⟩
  have hr : (G.deleteEdges {s(a, b)}).Reachable (ι x) (ι y) := by
    by_cases h : x ∈ side G ι a b
    · have h' := hs'.mp h
      simp only [side, mem_filter, mem_univ, true_and] at h h'
      exact h.trans h'.symm
    · have h' : x ∈ side G ι b a ∧ y ∈ side G ι b a := by
        rw [side_swap hG hab]
        simp [h, ← hs']
      simp only [side, mem_filter, mem_univ, true_and,
        show s(b, a) = s(a, b) from Sym2.eq_swap] at h'
      exact h'.1.trans h'.2.symm
  obtain ⟨q, hq⟩ := SimpleGraph.reachable_deleteEdges_iff_exists_walk.mp hr
  have hp := (hG.isAcyclic.subsingleton_path _ _).elim
    ⟨w.bypass, w.bypass_isPath⟩ ⟨q.bypass, q.bypass_isPath⟩
  have hmem := SimpleGraph.Walk.edge_mem_edges_of_mem_darts hd
  rw [show w.bypass = q.bypass from congrArg Subtype.val hp] at hmem
  exact hq (heq.symm ▸ q.edges_bypass_subset_edges hmem)

/-- On any finite tree with distinct taxa placed at leaves, split parsimony for a character
with nonempty alphabet equals the minimum number of changing edges over all vertex extensions.
This applies to both rooted and unrooted trees, without a binary branching hypothesis. -/
theorem splitParsimony_eq_charLength [Nonempty S] (hG : G.IsTree) (hi : Function.Injective ι)
    (hl : ∀ x, G.degree (ι x) = 1) (f : X → S) :
    splitParsimony (ofPhyloGraph hG hi hl) f = charLength G ι f := by
  classical
  let σ := Function.extend ι f (fun _ => Classical.ofNonempty)
  have hσ : IsExtension ι f σ := hi.extend_apply f _
  obtain ⟨τ, hτ, he⟩ := Nat.sInf_mem
    (s := {k | ∃ τ, IsExtension ι f τ ∧ changeNumber G τ = k}) ⟨_, σ, hσ, rfl⟩
  obtain ⟨D, hd, hf, hc⟩ := exists_best_splitCover (ofPhyloGraph hG hi hl) f
  exact le_antisymm ((splitCover_of_extension hG hi hl hτ).trans_eq he)
    ((extension_of_splitCover hG hd hf).trans_eq hc)

/-- On finite taxa and for any character with nonempty alphabet, the scores of both rooted
and unrooted phylogenetic trees are the split scores of their unrooted topologies. -/
theorem splitParsimony_models [Nonempty S] (f : X → S) :
    (∀ T : RootedPhyloTree X, splitParsimony (ofRootedPhyloTree T) f = charLength T.G T.label f) ∧
    (∀ T : UnrootedPhyloTree X,
      splitParsimony (ofUnrootedPhyloTree T) f = charLength T.G T.label f) :=
  ⟨fun T => splitParsimony_eq_charLength T.isTree T.label_injective T.degree_label f,
   fun T => splitParsimony_eq_charLength T.isTree T.label_injective
     (fun x => (T.degree_eq_one_iff _).mpr ⟨x, rfl⟩) f⟩

end Graph

/-! ## Metric laws -/

/-- A binary character on a finite taxon set scores at most one exactly when its true side
belongs to the topology. This includes the two constant characters of score zero. -/
theorem parsimony_binary_iff (T : ParsimonyTopology X) (A : Finset X) :
    splitParsimony T (fun x => decide (x ∈ A)) ≤ 1 ↔ A ∈ T.val := by
  constructor
  · intro h
    obtain ⟨D, hd, hf, hc⟩ := exists_best_splitCover T (fun x => decide (x ∈ A))
    by_cases ha : A = ∅
    · exact ha ▸ T.property.1
    by_cases hb : Aᶜ = ∅
    · rw [(compl_eq_empty_iff A).mp hb]
      simpa using T.property.2.2.1 ∅ T.property.1
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr ha
    obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.mpr hb
    rw [mem_compl] at hy
    have hn : D.Nonempty := by
      by_contra! he
      have := hf x y (by simp [he])
      simp [hx, hy] at this
    obtain ⟨B, rfl⟩ := card_eq_one.mp (le_antisymm (hc.trans_le h) (card_pos.mpr hn))
    have hB := hd (mem_singleton_self B)
    simp only [mem_singleton, forall_eq, decide_eq_decide] at hf
    have hxy : ¬ (x ∈ B ↔ y ∈ B) := fun he => hy ((hf x y he).mp hx)
    by_cases hxb : x ∈ B
    · suffices A = B by rwa [this]
      ext z
      have hz := hf z x
      have hz' := hf z y
      tauto
    · suffices A = Bᶜ by rw [this]; exact T.property.2.2.1 _ hB
      ext z
      rw [mem_compl]
      have hz := hf z x
      have hz' := hf z y
      tauto
  · intro h
    simpa using score_le_of_cover (T := T) (f := fun x => decide (x ∈ A))
      (singleton_subset_iff.mpr h) (by simp)

/-- A proper split of one finite tree topology absent from the other gives scores one and
at least two, respectively, for its binary character. -/
theorem parsimony_of_missing_split {T U : ParsimonyTopology X} {A : Finset X}
    (hT : A ∈ T.val) (hU : A ∉ U.val) :
    splitParsimony T (fun x => decide (x ∈ A)) = 1 ∧
      2 ≤ splitParsimony U (fun x => decide (x ∈ A)) := by
  have hu := not_le.mp (mt (parsimony_binary_iff U A).mp hU)
  refine ⟨le_antisymm ((parsimony_binary_iff T A).mpr hT) ?_, hu⟩
  obtain ⟨D, -, hf, hc⟩ := exists_best_splitCover T (fun x => decide (x ∈ A))
  by_contra! hz
  have he : D = ∅ := card_eq_zero.mp (by omega)
  have h := score_le_of_cover (T := U) (he ▸ empty_subset U.val : D ⊆ U.val) hf
  omega

/-- Maximum parsimony distance on finite taxon sets: the greatest absolute score difference
over characters with unrestricted state sets. Only the states in the image count. -/
noncomputable def maximumParsimonyDistance (T U : ParsimonyTopology X) : ℕ :=
  sSup {d | ∃ (S : Type) (f : X → S), Nat.dist (splitParsimony T f) (splitParsimony U f) = d}

private lemma score_range_bounded (T U : ParsimonyTopology X) :
    BddAbove {d | ∃ (S : Type) (f : X → S),
      Nat.dist (splitParsimony T f) (splitParsimony U f) = d} := by
  refine ⟨T.val.card + U.val.card, ?_⟩
  rintro _ ⟨S, f, rfl⟩
  obtain ⟨D, hd, -, hc⟩ := exists_best_splitCover T f
  obtain ⟨E, he, -, hec⟩ := exists_best_splitCover U f
  have := card_le_card hd
  have := card_le_card he
  unfold Nat.dist
  omega

/-- Every character on finite taxa has absolute score difference at most the maximum
parsimony distance. -/
theorem score_gap_le_maximumParsimonyDistance (T U : ParsimonyTopology X) (f : X → S) :
    Nat.dist (splitParsimony T f) (splitParsimony U f) ≤ maximumParsimonyDistance T U :=
  le_csSup (score_range_bounded T U) ⟨S, f, rfl⟩

private lemma exists_parsimony_maximizer (T U : ParsimonyTopology X) :
    ∃ (S : Type) (f : X → S), Nat.dist (splitParsimony T f) (splitParsimony U f) =
      maximumParsimonyDistance T U :=
  Nat.sSup_mem (s := {d | ∃ (S : Type) (f : X → S),
    Nat.dist (splitParsimony T f) (splitParsimony U f) = d})
    ⟨_, X, id, rfl⟩ (score_range_bounded T U)

/-- Maximum parsimony distance is a metric on unrooted phylogenetic topologies on a finite
set of taxa, including multifurcating trees. For rooted inputs, equality here means equality
of the underlying unrooted split systems, not equality of rooted trees. -/
theorem parsimony_metric (T U W : ParsimonyTopology X) :
    0 ≤ maximumParsimonyDistance T U ∧ (maximumParsimonyDistance T U = 0 ↔ T = U) ∧
      maximumParsimonyDistance T U = maximumParsimonyDistance U T ∧
      maximumParsimonyDistance T W ≤ maximumParsimonyDistance T U +
        maximumParsimonyDistance U W := by
  obtain ⟨S, f, hf⟩ := exists_parsimony_maximizer T U
  refine ⟨Nat.zero_le _, ⟨fun h => ?_, ?_⟩, ?_, ?_⟩
  · apply Subtype.ext
    ext A
    have hg := score_gap_le_maximumParsimonyDistance T U (fun x => decide (x ∈ A))
    rw [h, Nat.le_zero] at hg
    rw [← parsimony_binary_iff, ← parsimony_binary_iff, Nat.eq_of_dist_eq_zero hg]
  · rintro rfl
    exact hf.symm.trans (Nat.dist_self _)
  · obtain ⟨R, g, hg⟩ := exists_parsimony_maximizer U T
    apply le_antisymm
    · rw [← hf, Nat.dist_comm]
      exact score_gap_le_maximumParsimonyDistance _ _ _
    · rw [← hg, Nat.dist_comm]
      exact score_gap_le_maximumParsimonyDistance _ _ _
  · obtain ⟨R, g, hg⟩ := exists_parsimony_maximizer T W
    rw [← hg]
    exact (Nat.dist.triangle_inequality _ (splitParsimony U g) _).trans
      (Nat.add_le_add (score_gap_le_maximumParsimonyDistance _ _ _)
        (score_gap_le_maximumParsimonyDistance _ _ _))

/-! ## Convex refinements -/

/-- A character on a finite taxon set is convex if its score is the number of distinct
observed states minus one, with subtraction in the natural numbers. -/
def IsConvexCharacter (T : ParsimonyTopology X) (f : X → S) : Prop :=
  splitParsimony T f = (Set.range f).ncard - 1

private def splitSignature (D : Finset (Finset X)) (x : X) := D.filter (x ∈ ·)

omit [Fintype X] in
private lemma splitSignature_eq {D : Finset (Finset X)} {x y : X} :
    splitSignature D x = splitSignature D y ↔ ∀ B ∈ D, x ∈ B ↔ y ∈ B := by
  simp only [Finset.ext_iff, splitSignature, mem_filter]
  exact forall_congr' fun B => by tauto

-- Removing an essential split coalesces exactly two classes. Compatibility ensures that
-- no second pair of distinct classes can coalesce at the same time.
private lemma parsimony_signature_card [Nonempty X] {T : ParsimonyTopology X}
    {D : Finset (Finset X)} (hd : D ⊆ T.val)
    (h : ∀ A ∈ D, ∃ x ∈ A, ∃ y ∈ Aᶜ, ∀ B ∈ D, B ≠ A → (x ∈ B ↔ y ∈ B)) :
    (univ.image (splitSignature D)).card = D.card + 1 := by
  induction D using Finset.induction_on with
  | empty =>
    rw [show splitSignature (∅ : Finset (Finset X)) = fun _ => ∅ by funext; simp [splitSignature]]
    rw [image_const univ_nonempty, card_singleton, card_empty]
  | @insert A D ha ih =>
    obtain ⟨hat, hdt⟩ := insert_subset_iff.mp hd
    have old := ih hdt (by
      intro B hb
      obtain ⟨x, hx, y, hy, hxy⟩ := h B (mem_insert_of_mem hb)
      exact ⟨x, hx, y, hy, fun C hc => hxy C (mem_insert_of_mem hc)⟩)
    let q := splitSignature D
    let L := A.image q
    let R := Aᶜ.image q
    obtain ⟨x, hx, y, hy, hxy⟩ := h A (mem_insert_self _ _)
    have he : q x = q y := splitSignature_eq.mpr fun B hb =>
      hxy B (mem_insert_of_mem hb) (ne_of_mem_of_not_mem hb ha)
    have hi : L ∩ R = {q x} := by
      refine eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr
        ⟨mem_image_of_mem q hx, he.symm ▸ mem_image_of_mem q hy⟩, ?_⟩
      intro z hz
      obtain ⟨hz₁, hz₂⟩ := mem_inter.mp hz
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hz₁
      obtain ⟨v, hv, hvu⟩ := mem_image.mp hz₂
      apply splitSignature_eq.mpr
      intro B hb
      have h₁ := splitSignature_eq.mp he B hb
      have h₂ := splitSignature_eq.mp hvu B hb
      have hc := T.property.2.2.2 A hat B (hdt hb)
      rcases hc with h | h | h | h
      · exact iff_of_false (disjoint_left.mp h hu) (disjoint_left.mp h hx)
      · simp only [disjoint_compl_right_iff] at h
        exact iff_of_true (h hu) (h hx)
      · exact iff_of_false (h₂.not.mp (disjoint_left.mp h hv)) (h₁.not.mpr (disjoint_left.mp h hy))
      · rw [disjoint_compl_right_iff] at h
        exact iff_of_true (h₂.mp (h hv)) (h₁.mpr (h hy))
    have hu : L ∪ R = univ.image q := by rw [← image_union, union_compl]
    have hcard := card_union_add_card_inter L R
    rw [hi, card_singleton, hu, show (univ.image q).card = _ from old] at hcard
    have hn : ∀ P ∈ L ∪ R, A ∉ P := by
      rw [hu]
      intro P hp
      obtain ⟨z, -, rfl⟩ := mem_image.mp hp
      exact fun he' => ha (mem_filter.mp he').1
    have new : univ.image (splitSignature (insert A D)) = L.image (insert A) ∪ R := by
      rw [← union_compl A, image_union]
      congr 1
      · unfold L
        rw [image_image]
        exact image_congr fun z hz => by
          simp [q, splitSignature, filter_insert, show z ∈ A from hz]
      · exact image_congr fun z hz => by simp [q, splitSignature, filter_insert, mem_compl.mp hz]
    have hinj : Set.InjOn (insert A) (L : Set (Finset (Finset X))) := by
      intro P hp Q hq heq
      have h' := congrArg (fun s : Finset (Finset X) => s.erase A) heq
      simpa [hn P (mem_union_left _ hp), hn Q (mem_union_left _ hq)] using h'
    have hdis : Disjoint (L.image (insert A)) R := by
      rw [disjoint_left]
      intro P hp hr
      obtain ⟨Q, -, rfl⟩ := mem_image.mp hp
      exact hn _ (mem_union_right _ hr) (mem_insert_self _ _)
    rw [new, card_union_of_disjoint hdis, card_image_of_injOn hinj, card_insert_of_notMem ha]
    omega

private lemma best_cover_essential [Nonempty X] {T : ParsimonyTopology X} {f : X → S}
    {D : Finset (Finset X)} (hd : D ⊆ T.val)
    (hf : ∀ x y, (∀ A ∈ D, x ∈ A ↔ y ∈ A) → f x = f y) (hc : D.card = splitParsimony T f) :
    (Set.range (splitSignature D)).ncard = splitParsimony T f + 1 := by
  rw [← Fintype.coe_image_univ, Set.ncard_coe_finset, ← hc]
  apply parsimony_signature_card hd
  intro A ha
  have hnot : ¬ ∀ x y, (∀ B ∈ D.erase A, x ∈ B ↔ y ∈ B) → f x = f y := by
    intro h
    have hle := score_le_of_cover ((erase_subset A D).trans hd) h
    exact (card_erase_lt_of_mem ha).not_ge (hc.trans_le hle)
  push Not at hnot
  obtain ⟨x, y, he, hne⟩ := hnot
  have hxy : ¬ (x ∈ A ↔ y ∈ A) := by
    intro h
    apply hne (hf x y ?_)
    intro B hb
    by_cases hba : B = A
    · exact hba ▸ h
    exact he B (mem_erase.mpr ⟨hba, hb⟩)
  by_cases hx : x ∈ A
  · exact ⟨x, hx, y, mem_compl.mpr (by tauto), fun B hb hn => he B (mem_erase.mpr ⟨hn, hb⟩)⟩
  · exact ⟨y, by tauto, x, mem_compl.mpr hx, fun B hb hn => (he B (mem_erase.mpr ⟨hn, hb⟩)).symm⟩

private lemma card_image_of_factor {Y R : Type} [Finite Y] [Nonempty Y] {f : Y → S} {g : Y → R}
    (h : f.FactorsThrough g) : (Set.range f).ncard ≤ (Set.range g).ncard := by
  classical
  obtain ⟨x⟩ := ‹Nonempty Y›
  let r := Function.extend g f (fun _ => f x)
  have he : Set.range f = r '' Set.range g := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun y => (h.extend_apply (fun _ => f x) y).symm)
  rw [he]
  exact Set.ncard_image_le

/-- On a finite tree topology, a character with `r` observed states scores at least `r - 1`. -/
theorem parsimony_card_le (T : ParsimonyTopology X) (f : X → S) :
    (Set.range f).ncard ≤ splitParsimony T f + 1 := by
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [Set.range_eq_empty, Set.ncard_empty]
    exact Nat.zero_le _
  obtain ⟨D, hd, hf, hc⟩ := exists_best_splitCover T f
  rw [← best_cover_essential hd hf hc]
  exact card_image_of_factor (fun x y he => hf x y (splitSignature_eq.mp he))

/-- A character on finite taxa is convex exactly when its score is at most the number of
observed states minus one, with natural subtraction. -/
theorem isConvexCharacter_iff (T : ParsimonyTopology X) (f : X → S) :
    IsConvexCharacter T f ↔ splitParsimony T f ≤ (Set.range f).ncard - 1 :=
  ⟨fun h => le_of_eq h,
   fun h => le_antisymm h (Nat.sub_le_iff_le_add.mpr (parsimony_card_le T f))⟩

private lemma splitParsimony_mono {R : Type} {f : X → S} {g : X → R}
    (h : f.FactorsThrough g) (T : ParsimonyTopology X) :
    splitParsimony T f ≤ splitParsimony T g := by
  obtain ⟨D, hd, hg, hc⟩ := exists_best_splitCover T g
  exact (score_le_of_cover hd fun x y he => h (hg x y he)).trans_eq hc

/-- For a character scoring no less on `T` than on `U`, there is a refinement with at least
as many observed states, convex on `U`, with the same score there and no smaller absolute
score gap. The finite taxon set is nonempty. Interchanging the trees covers the other order. -/
theorem exists_convex_refinement [Nonempty X] (T U : ParsimonyTopology X) (f : X → S)
    (h : splitParsimony U f ≤ splitParsimony T f) :
    ∃ (R : Type) (g : X → R), f.FactorsThrough g ∧ (Set.range f).ncard ≤ (Set.range g).ncard ∧
      IsConvexCharacter U g ∧ splitParsimony U g = splitParsimony U f ∧
      Nat.dist (splitParsimony T f) (splitParsimony U f) ≤
        Nat.dist (splitParsimony T g) (splitParsimony U g) := by
  obtain ⟨D, hd, hf, hc⟩ := exists_best_splitCover U f
  let g := splitSignature D
  have hfg : f.FactorsThrough g := fun x y he => hf x y (splitSignature_eq.mp he)
  have he : splitParsimony U g = splitParsimony U f := by
    refine le_antisymm (hc ▸ ?_) (splitParsimony_mono hfg U)
    exact score_le_of_cover hd fun _ _ hxy => splitSignature_eq.mpr hxy
  refine ⟨_, g, hfg, card_image_of_factor hfg, ?_, he, ?_⟩
  · unfold IsConvexCharacter
    rw [he, show (Set.range g).ncard = _ from best_cover_essential hd hf hc]
    simp
  · have := splitParsimony_mono hfg T
    unfold Nat.dist
    omega

/-- On a finite nonempty taxon set, some character convex on at least one of the two trees
attains the maximum parsimony distance. -/
theorem exists_convex_maximiser [Nonempty X] (T U : ParsimonyTopology X) :
    ∃ (S : Type) (f : X → S), (IsConvexCharacter T f ∨ IsConvexCharacter U f) ∧
      Nat.dist (splitParsimony T f) (splitParsimony U f) = maximumParsimonyDistance T U := by
  obtain ⟨S, f, hf⟩ := exists_parsimony_maximizer T U
  rcases le_total (splitParsimony U f) (splitParsimony T f) with h | h
  · obtain ⟨R, g, -, -, hc, -, hg⟩ := exists_convex_refinement T U f h
    exact ⟨R, g, Or.inr hc, le_antisymm (score_gap_le_maximumParsimonyDistance T U g)
      (hf.symm.trans_le hg)⟩
  · obtain ⟨R, g, -, -, hc, -, hg⟩ := exists_convex_refinement U T f h
    rw [Nat.dist_comm, Nat.dist_comm (splitParsimony U g)] at hg
    exact ⟨R, g, Or.inl hc, le_antisymm (score_gap_le_maximumParsimonyDistance T U g)
      (hf.symm.trans_le hg)⟩

/-! ## Diameter -/

-- Separate the exceptions to a most frequent state with pendant edges.
private lemma gap_bound_of_frequency [Nonempty X] (T U : ParsimonyTopology X) (f : X → S) :
    ∃ m : ℕ, Fintype.card X ≤ (Set.range f).ncard * m ∧
      Nat.dist (splitParsimony T f) (splitParsimony U f) + (Set.range f).ncard + m ≤
        Fintype.card X + 1 := by
  classical
  let C (s : S) := univ.filter fun x => f x = s
  obtain ⟨s, -, hs⟩ := exists_max_image (univ.image f) (fun s => (C s).card)
    (univ_nonempty.image f)
  have hbound (W : ParsimonyTopology X) : splitParsimony W f + (C s).card ≤ Fintype.card X := by
    let D := (C s)ᶜ.image fun x => ({x} : Finset X)
    have hd : D ⊆ W.val := by
      intro A hA
      obtain ⟨x, -, rfl⟩ := mem_image.mp hA
      exact W.property.2.1 x
    have he : splitParsimony W f ≤ D.card := by
      apply score_le_of_cover hd
      intro x y hxy
      by_cases h : x = y
      · rw [h]
      have hx : x ∈ C s := by
        by_contra hnot
        exact h (mem_singleton.mp ((hxy {x} (mem_image_of_mem _ (mem_compl.mpr hnot))).mp
          (mem_singleton_self x))).symm
      have hy : y ∈ C s := by
        by_contra hnot
        exact h (mem_singleton.mp ((hxy {y} (mem_image_of_mem _ (mem_compl.mpr hnot))).mpr
          (mem_singleton_self y)))
      exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have hle : D.card ≤ (C s)ᶜ.card := card_image_le
    rw [card_compl] at hle
    have := card_le_univ (C s)
    omega
  refine ⟨(C s).card, ?_, ?_⟩
  · rw [← Fintype.coe_image_univ, Set.ncard_coe_finset]
    calc
      Fintype.card X = ∑ a ∈ univ.image f, (C a).card := by
        simpa only [card_univ] using card_eq_sum_card_image f univ
      _ ≤ _ := by simpa using sum_le_card_nsmul _ _ _ hs
  · have ht := hbound T
    have hu := hbound U
    have ht' := parsimony_card_le T f
    have hu' := parsimony_card_le U f
    unfold Nat.dist
    omega

/-- For any two phylogenetic topologies on `n` finite nonempty taxa the maximum parsimony
distance is at most `n - 2 √n + 1`, with no branching restriction. -/
theorem parsimony_diameter_bound [Nonempty X] (T U : ParsimonyTopology X) :
    (maximumParsimonyDistance T U : ℝ) ≤
      Fintype.card X - 2 * Real.sqrt (Fintype.card X) + 1 := by
  obtain ⟨S, f, hf⟩ := exists_parsimony_maximizer T U
  obtain ⟨m, hn, hg⟩ := gap_bound_of_frequency T U f
  rw [hf] at hg
  let r := (Set.range f).ncard
  have hn' : (Fintype.card X : ℝ) ≤ (r : ℝ) * m := by exact_mod_cast hn
  have hg' : (maximumParsimonyDistance T U : ℝ) + r + m ≤ Fintype.card X + (1 : ℝ) := by
    exact_mod_cast hg
  have ham : Real.sqrt (Fintype.card X) ≤ ((r : ℝ) + m) / 2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [sq_nonneg ((r : ℝ) - m)]⟩
  linarith

/-- On `(r + 1)²` taxa, a character using at most `r` states has absolute parsimony gap
strictly smaller than `r²` on any two phylogenetic topologies. -/
theorem strict_parsimony_gap {r : ℕ} (hn : Fintype.card X = (r + 1) ^ 2)
    (T U : ParsimonyTopology X) (f : X → S) (hr : (Set.range f).ncard ≤ r) :
    Nat.dist (splitParsimony T f) (splitParsimony U f) < r ^ 2 := by
  have : Nonempty X := Fintype.card_pos_iff.mp (by rw [hn]; positivity)
  obtain ⟨m, hm, hg⟩ := gap_bound_of_frequency T U f
  rw [hn] at hm hg
  by_contra! he
  have hle : (Set.range f).ncard + m ≤ 2 * r + 2 := by nlinarith
  nlinarith [Nat.mul_le_mul_left (Set.range f).ncard hle,
    sq_nonneg ((r : ℤ) - (Set.range f).ncard)]

end Phylogenetics.ParsimonySplits
