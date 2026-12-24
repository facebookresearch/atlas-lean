/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.ParsimonySplits
public import CSLibExt.Biology.ComputationalBiology.RootedSPRAgreementForestDefs
public import Mathlib.Data.ENat.Lattice

/-!
# Maximum parsimony and subtree prune and regraft

We use the split representation of binary tree restrictions. A regraft preserves the rooted
shape of the pruned part and the unrooted restriction to the remaining taxa.

Page credit: M. Fischer and S. Kelk, *On the Maximum Parsimony distance between phylogenetic
trees*, arXiv:1402.1553 (2014), §3 (not read; unverified).
-/

public section

namespace Phylogenetics.ParsimonySplits

open Finset Cslib.Bioinformatics.Phylogenetics.Splits
open Cslib.Bioinformatics.Phylogenetics.NeighborJoining
open Cslib.Bioinformatics.Phylogenetics.TreeBridge
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open WantedExt.Biology.ComputationalBiology.RootedSPRAgreementForestWanted

variable {X Y : Type} [Fintype X] [DecidableEq X]

/-- The unrooted topology of the restriction of a binary tree to a finite set of distinct
leaves. In the root-marker convention, keeping just the ordinary taxa forgets the root. -/
noncomputable def ofBinaryRestriction (T : UnrootedBinaryTree Y) (i : X ↪ Y) :
    ParsimonyTopology X :=
  ofPhyloGraph T.isTree ((isBinaryPhylogeneticTree_of_unrooted T).2.1.comp i.injective)
    (fun x => (T.label (i x)).property)

/-- Directional split agreement for a subtree regraft with pruned taxon set `A` on finite
leaf labels. Every split of `T` cutting `A` must remain in `U`, including its orientation
relative to the rest. All other splits must still occur when restricted to the complement. -/
def RegraftAgreement (A : Finset X) (T U : ParsimonyTopology X) : Prop :=
  ∀ B ∈ T.val, B ∈ U.val ∨
    ((∀ x ∈ A, ∀ y ∈ A, x ∈ B ↔ y ∈ B) ∧ ∃ C ∈ U.val, ∀ x ∉ A, x ∈ B ↔ x ∈ C)

/-- One unrooted subtree prune and regraft in split coordinates, allowing a stationary step:
there is a common pruned side with the same rooted subtree and the same unrooted remaining
restriction. Both inputs have the topology of a restriction of a binary tree. -/
def SplitRegraft (T U : ParsimonyTopology X) : Prop :=
  (∀ W ∈ ({T, U} : Set (ParsimonyTopology X)),
    ∃ (Y : Type) (V : UnrootedBinaryTree Y) (i : X ↪ Y), W = ofBinaryRestriction V i) ∧
  ∃ A ∈ T.val, A ∈ U.val ∧ RegraftAgreement A T U ∧ RegraftAgreement A U T

/-- Unrooted SPR distance between binary topologies on finite taxa, as the infimum of lengths
of split regraft sequences. The infimum of an empty family is infinity. -/
noncomputable def splitRegraftDistance (T U : ParsimonyTopology X) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : ∃ p : Fin (k + 1) → ParsimonyTopology X, p 0 = T ∧ p (Fin.last k) = U ∧
    ∀ i : Fin k, SplitRegraft (p i.castSucc) (p i.succ)), (k : ℕ∞)

/-- A sequence of `k` unrooted split regrafts on finite taxa gives an upper bound `k` on
the SPR distance between its endpoints. -/
theorem splitRegraftDistance_le_of_path {k : ℕ} (p : Fin (k + 1) → ParsimonyTopology X)
    (hp : ∀ i : Fin k, SplitRegraft (p i.castSucc) (p i.succ)) :
    splitRegraftDistance (p 0) (p (Fin.last k)) ≤ (k : ℕ∞) :=
  iInf_le_of_le k (iInf_le_of_le ⟨p, rfl, rfl, hp⟩ le_rfl)

-- Transfer one separating family, adding the pruned side itself.
private lemma regraft_score_bound {A : Finset X} {T U : ParsimonyTopology X}
    (ha : A ∈ U.val) (h : RegraftAgreement A T U) {S : Type} (f : X → S) :
    splitParsimony U f ≤ splitParsimony T f + 1 := by
  obtain ⟨D, hd, hc, hf⟩ := (splitParsimony_le_iff T f _).mp le_rfl
  have hmatch : ∀ B : D, ∃ C ∈ U.val, ∀ x y, (x ∈ A ↔ y ∈ A) → (x ∈ C ↔ y ∈ C) →
      (x ∈ B.val ↔ y ∈ B.val) := by
    intro B
    rcases h B (hd B.property) with hb | ⟨hb, C, hC, hbc⟩
    · exact ⟨B, hb, fun _ _ _ => id⟩
    refine ⟨C, hC, fun x y hxy he => ?_⟩
    by_cases hx : x ∈ A
    · exact hb x hx y (hxy.mp hx)
    · exact (hbc x hx).trans (he.trans (hbc y (hxy.not.mp hx)).symm)
  choose c hmem hsep using hmatch
  apply (splitParsimony_le_iff U f _).mpr
  refine ⟨insert A (univ.image c), insert_subset ha ?_, ?_, ?_⟩
  · intro C hv
    obtain ⟨B, -, rfl⟩ := mem_image.mp hv
    exact hmem B
  · refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    exact card_image_le.trans (by simpa using hc)
  · intro x y he
    apply hf x y
    intro B hb
    exact hsep ⟨B, hb⟩ x y (he A (mem_insert_self _ _))
      (he _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))))

/-- For binary unrooted topologies on finite taxa, every absolute character score difference
and the maximum parsimony distance are bounded by the unrooted SPR distance. The inequalities
also hold for an unreachable pair in the extended natural numbers. -/
theorem parsimony_spr_bound (T U : ParsimonyTopology X) :
    (∀ (S : Type) (f : X → S), (Nat.dist (splitParsimony T f) (splitParsimony U f) : ℕ∞) ≤
      splitRegraftDistance T U) ∧
      (maximumParsimonyDistance T U : ℕ∞) ≤ splitRegraftDistance T U := by
  suffices hm : (maximumParsimonyDistance T U : ℕ∞) ≤ splitRegraftDistance T U from
    ⟨fun _ f => (ENat.natCast_le_natCast.mpr
      (score_gap_le_maximumParsimonyDistance T U f)).trans hm, hm⟩
  apply le_iInf
  intro k
  apply le_iInf
  rintro ⟨p, h0, hk, hs⟩
  apply ENat.natCast_le_natCast.mpr
  rcases isEmpty_or_nonempty X with hX | hX
  · have he : T = U := by
      apply Subtype.ext
      ext s
      rw [eq_empty_of_isEmpty s]
      exact iff_of_true T.property.1 U.property.1
    exact ((parsimony_metric T U T).2.1.mpr he).trans_le (Nat.zero_le _)
  obtain ⟨S, f, -, hf⟩ := exists_convex_maximiser T U
  rw [← hf]
  have hdist (i : Fin (k + 1)) :
      Nat.dist (splitParsimony T f) (splitParsimony (p i) f) ≤ i.val := by
    induction i using Fin.induction with
    | zero => simp [h0]
    | succ i ih =>
      obtain ⟨-, A, hA, hA', h₁, h₂⟩ := hs i
      have hle := regraft_score_bound hA' h₁ f
      have hge := regraft_score_bound hA h₂ f
      refine (Nat.dist.triangle_inequality _ (splitParsimony (p i.castSucc) f) _).trans
        (Nat.add_le_add ih ?_)
      unfold Nat.dist
      omega
  simpa [hk] using hdist (Fin.last k)

/-! ## Removing the root marker -/

open WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted in
/-- On finite binary trees with a finite nonempty retained leaf set, the greatest absolute
difference of character lengths on the two original graphs equals the maximum parsimony
distance of the unrooted restrictions. In the rooted presentation the retained leaves are
all ordinary taxa, excluding the marker for the root. -/
theorem isGreatest_ofBinaryRestriction [Nonempty X] (T U : UnrootedBinaryTree Y) (i : X ↪ Y) :
    IsGreatest {d | ∃ (S : Type) (f : X → S),
      Nat.dist (charLength T.G (fun x => (T.label (i x)).val) f)
        (charLength U.G (fun x => (U.label (i x)).val) f) = d}
      (maximumParsimonyDistance (ofBinaryRestriction T i) (ofBinaryRestriction U i)) := by
  have he (V : UnrootedBinaryTree Y) {S : Type} (f : X → S) :
      charLength V.G (fun x => (V.label (i x)).val) f =
        splitParsimony (ofBinaryRestriction V i) f := by
    have : Nonempty S := Nonempty.map f inferInstance
    exact (splitParsimony_eq_charLength V.isTree
      ((isBinaryPhylogeneticTree_of_unrooted V).2.1.comp i.injective)
      (fun x => (V.label (i x)).property) f).symm
  constructor
  · obtain ⟨S, f, -, hf⟩ := exists_convex_maximiser (ofBinaryRestriction T i)
      (ofBinaryRestriction U i)
    exact ⟨S, f, by rw [he, he, hf]⟩
  · rintro _ ⟨S, f, rfl⟩
    rw [he, he]
    exact score_gap_le_maximumParsimonyDistance _ _ _

variable [Fintype Y] [DecidableEq Y]

/-- On the full set of leaves of a finite binary tree, the topology consists of its edge
splits together with the two constant sides. -/
theorem ofBinaryRestriction_id (T : UnrootedBinaryTree Y) :
    (ofBinaryRestriction T (Function.Embedding.refl Y)).val =
      insert ∅ (insert univ (edgeSplits T)) := by
  ext A
  rw [ofBinaryRestriction, mem_ofPhyloGraph]
  simp only [mem_insert, edgeSplits, mem_image, mem_filter, mem_product, mem_univ, true_and,
    Prod.exists]
  refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
  constructor
  · rintro ⟨u, v, huv, rfl⟩
    exact ⟨v, u, huv.symm, edgeSide_eq_side T huv.symm⟩
  · rintro ⟨u, v, huv, rfl⟩
    exact ⟨v, u, huv.symm, (edgeSide_eq_side T huv).symm⟩

/-- For a binary tree on finite leaves and an injection of a finite taxon set into the leaves,
the restricted split sides are the inverse images of the original sides, including constants. -/
theorem mem_ofBinaryRestriction (T : UnrootedBinaryTree Y) (i : X ↪ Y) (A : Finset X) :
    A ∈ (ofBinaryRestriction T i).val ↔
      ∃ B ∈ (ofBinaryRestriction T (Function.Embedding.refl Y)).val,
        ∀ x, x ∈ A ↔ i x ∈ B := by
  classical
  simp only [ofBinaryRestriction, mem_ofPhyloGraph]
  constructor
  · rintro (rfl | rfl | ⟨u, v, huv, rfl⟩)
    · exact ⟨∅, Or.inl rfl, by simp⟩
    · exact ⟨univ, Or.inr (Or.inl rfl), by simp⟩
    · exact ⟨_, Or.inr (Or.inr ⟨u, v, huv, rfl⟩), fun x => by simp [side]⟩
  · rintro ⟨B, rfl | rfl | ⟨u, v, huv, rfl⟩, h⟩
    · exact Or.inl (by ext x; simp [h])
    · exact Or.inr (Or.inl (by ext x; simp [h]))
    · exact Or.inr (Or.inr ⟨u, v, huv, by ext x; rw [h]; simp [side]⟩)

local notation "F" T:arg => ofBinaryRestriction T (Function.Embedding.refl Y)

-- All sides avoiding ρ and containing x form a chain. Take its smallest member covering
-- the requested leaves; each excluded leaf z can be avoided by one such member.
private lemma transfer_cluster_of_triplets {ρ : Y} {T U : UnrootedBinaryTree Y} {L B : Finset Y}
    (h : RootedRestrictionsAgree ρ T U L) (hb : B ∈ (F T).val) (hρ : ρ ∉ B) :
    ∃ C ∈ (F U).val, ρ ∉ C ∧ ∀ x ∈ L, x ∈ B ↔ x ∈ C := by
  by_cases hne : (B ∩ L).Nonempty
  swap
  · refine ⟨∅, (F U).property.1, notMem_empty _, fun x hx => ?_⟩
    exact iff_of_false (fun he => hne ⟨x, mem_inter.mpr ⟨he, hx⟩⟩) (notMem_empty _)
  obtain ⟨x, hx⟩ := hne
  obtain ⟨hxb, hxl⟩ := mem_inter.mp hx
  have hxr : x ≠ ρ := ne_of_mem_of_not_mem hxb hρ
  have hb' : B ∈ edgeSplits T := by
    rw [ofBinaryRestriction_id, mem_insert, mem_insert] at hb
    exact (hb.resolve_left (ne_empty_of_mem hxb)).resolve_left (fun he => hρ (he ▸ mem_univ _))
  have chain {C D : Finset Y} (hc : C ∈ (F U).val) (hd : D ∈ (F U).val)
      (hrc : ρ ∉ C) (hrd : ρ ∉ D) (hxc : x ∈ C) (hxd : x ∈ D) : C ⊆ D ∨ D ⊆ C := by
    have hcomp := (compatible_iff_nested_or_disjoint hrc hrd).mp
      ((F U).property.2.2.2 _ hc _ hd)
    exact hcomp.imp_right fun ht => ht.resolve_right fun he => disjoint_left.mp he hxc hxd
  let G := (F U).val.filter fun C => ρ ∉ C ∧ B ∩ L ⊆ C
  have hall : {ρ}ᶜ ∈ G := mem_filter.mpr
    ⟨(F U).property.2.2.1 _ ((F U).property.2.1 ρ), by simp,
     fun y hy => mem_compl.mpr (by
       rw [mem_singleton]; exact ne_of_mem_of_not_mem (mem_inter.mp hy).1 hρ)⟩
  obtain ⟨C, hc, hmin⟩ := exists_min_image G Finset.card ⟨_, hall⟩
  obtain ⟨hcu, hrc, hbc⟩ := mem_filter.mp hc
  refine ⟨C, hcu, hrc, fun z hz => ⟨fun hzb => hbc (mem_inter.mpr ⟨hzb, hz⟩), fun hzc => ?_⟩⟩
  by_contra hzb
  have hzr := ne_of_mem_of_not_mem hzc hrc
  have hxz := ne_of_mem_of_not_mem hxb hzb
  let K := (F U).val.filter fun D => ρ ∉ D ∧ z ∉ D ∧ x ∈ D
  have hsing : {x} ∈ K := mem_filter.mpr ⟨(F U).property.2.1 x, by simp [hxr.symm, hxz.symm]⟩
  obtain ⟨D, hd, hmax⟩ := exists_max_image K Finset.card ⟨_, hsing⟩
  obtain ⟨hdu, hrd, hzd, hxd⟩ := mem_filter.mp hd
  have hbd : B ∩ L ⊆ D := by
    intro y hy
    obtain ⟨hyb, hyl⟩ := mem_inter.mp hy
    by_cases hxy : x = y
    · exact hxy ▸ hxd
    have hyz := ne_of_mem_of_not_mem hyb hzb
    have hyr := ne_of_mem_of_not_mem hyb hρ
    obtain ⟨E, he, hxe, hye, hze, hre⟩ :=
      (h x hxl y hyl z hz (by simp [hxy, hxz, hxr, hyz, hyr, hzr])).mp
        ⟨B, hb', hxb, hyb, hzb, hρ⟩
    have heu : E ∈ (F U).val := by simp [ofBinaryRestriction_id, he]
    rcases chain heu hdu hre hrd hxe hxd with hs | hs
    · exact hs hye
    · rwa [eq_of_subset_of_card_le hs (hmax E (mem_filter.mpr ⟨heu, hre, hze, hxe⟩))]
  rcases chain hcu hdu hrc hrd (hbc hx) hxd with hs | hs
  · exact hzd (hs hzc)
  · exact hzd ((eq_of_subset_of_card_le hs (hmin D (mem_filter.mpr ⟨hdu, hrd, hbd⟩))).symm ▸ hzc)

private lemma rooted_trace_agree {ρ : Y} {T U : UnrootedBinaryTree Y} {L B : Finset Y}
    (h : RootedRestrictionsAgree ρ T U L) (hb : B ∈ (F T).val) :
    ∃ C ∈ (F U).val, ∀ x ∈ L, x ∈ B ↔ x ∈ C := by
  by_cases hρ : ρ ∈ B
  · obtain ⟨C, hc, -, he⟩ := transfer_cluster_of_triplets h ((F T).property.2.2.1 _ hb)
      (by simpa using hρ)
    exact ⟨Cᶜ, (F U).property.2.2.1 _ hc, fun x hx => by simpa using (he x hx).not⟩
  · obtain ⟨C, hc, -, he⟩ := transfer_cluster_of_triplets h hb hρ
    exact ⟨C, hc, he⟩

private lemma outside_constant_of_compatible {A B : Finset Y} (hc : Compatible A B)
    (hn : ¬ ∀ x ∈ A, ∀ y ∈ A, x ∈ B ↔ y ∈ B) {u v : Y} (hu : u ∉ A) (hv : v ∉ A) :
    u ∈ B ↔ v ∈ B := by
  rcases hc with h | h | h | h
  · exact (hn fun _ hx _ hy => iff_of_false (disjoint_left.mp h hx) (disjoint_left.mp h hy)).elim
  · rw [disjoint_compl_right_iff] at h
    exact (hn fun _ hx _ hy => iff_of_true (h hx) (h hy)).elim
  · exact iff_of_false (disjoint_left.mp h (mem_compl.mpr hu))
      (disjoint_left.mp h (mem_compl.mpr hv))
  · rw [disjoint_compl_right_iff] at h
    exact iff_of_true (h (mem_compl.mpr hu)) (h (mem_compl.mpr hv))

private lemma projected_regraft_agreement {ρ : Y} {T U : UnrootedBinaryTree Y} {A : Finset Y}
    (hr : ρ ∉ A) (ha : A ∈ (F T).val) (ha' : A ∈ (F U).val)
    (h₁ : RootedRestrictionsAgree ρ T U Aᶜ) (h₂ : RootedRestrictionsAgree ρ T U (insert ρ A))
    (i : X ↪ Y) : RegraftAgreement (univ.filter fun x => i x ∈ A)
      (ofBinaryRestriction T i) (ofBinaryRestriction U i) := by
  intro B hb
  obtain ⟨P, hp, hbp⟩ := (mem_ofBinaryRestriction T i B).mp hb
  by_cases h : ∀ x ∈ A, ∀ y ∈ A, x ∈ P ↔ y ∈ P
  · obtain ⟨Q, hq, he⟩ := rooted_trace_agree h₁ hp
    right
    refine ⟨fun x hx y hy => (hbp x).trans ((h _ (mem_filter.mp hx).2 _
      (mem_filter.mp hy).2).trans (hbp y).symm), univ.filter (fun x => i x ∈ Q), ?_, ?_⟩
    · exact (mem_ofBinaryRestriction U i _).mpr ⟨Q, hq, by simp⟩
    · intro x hx
      have hx' : i x ∉ A := by simpa using hx
      simpa only [mem_filter, mem_univ, true_and] using (hbp x).trans (he _ (mem_compl.mpr hx'))
  · obtain ⟨Q, hq, he⟩ := rooted_trace_agree h₂ hp
    have hn : ¬ ∀ x ∈ A, ∀ y ∈ A, x ∈ Q ↔ y ∈ Q := by
      intro hc
      exact h fun x hx y hy => (he x (mem_insert_of_mem hx)).trans
        ((hc x hx y hy).trans (he y (mem_insert_of_mem hy)).symm)
    left
    apply (mem_ofBinaryRestriction U i B).mpr
    refine ⟨Q, hq, fun x => (hbp x).trans ?_⟩
    by_cases hx : i x ∈ A
    · exact he _ (mem_insert_of_mem hx)
    · exact (outside_constant_of_compatible ((F T).property.2.2.2 _ ha _ hp) h hx hr).trans
        ((he _ (mem_insert_self _ _)).trans (outside_constant_of_compatible
          ((F U).property.2.2.2 _ ha' _ hq) hn hr hx))

private lemma regraft_of_rspr {ρ : Y} {T U : UnrootedBinaryTree Y}
    (h : IsRSPRStep ρ T U) (i : X ↪ Y) :
    SplitRegraft (ofBinaryRestriction T i) (ofBinaryRestriction U i) := by
  obtain ⟨A, hr, ht, hu, h₁, h₂⟩ := h
  have ht' : A ∈ (F T).val := by simp [ofBinaryRestriction_id, ht]
  have hu' : A ∈ (F U).val := by simp [ofBinaryRestriction_id, hu]
  refine ⟨?_, univ.filter (fun x => i x ∈ A), (mem_ofBinaryRestriction T i _).mpr
    ⟨A, ht', by simp⟩, (mem_ofBinaryRestriction U i _).mpr ⟨A, hu', by simp⟩,
    projected_regraft_agreement hr ht' hu' h₁ h₂ i,
    projected_regraft_agreement hr hu' ht' (fun a ha b hb c hc hn => (h₁ a ha b hb c hc hn).symm)
      (fun a ha b hb c hc hn => (h₂ a ha b hb c hc hn).symm) i⟩
  intro W hw
  rcases (Set.mem_insert_iff.mp hw) with rfl | hw
  · exact ⟨Y, T, i, rfl⟩
  · exact ⟨Y, U, i, Set.mem_singleton_iff.mp hw⟩

open Classical in
/-- Rooted SPR distance in extended naturals for binary trees on a finite leaf set with a
special leaf `ρ` marking the root. This uses the least number of rooted SPR moves when a
sequence exists, and infinity otherwise. -/
noncomputable def rsprDistExtended (ρ : Y) (T U : UnrootedBinaryTree Y) : ℕ∞ :=
  if ∃ k, RSPRReachIn ρ k T U then (rsprDist ρ T U : ℕ∞) else ⊤

/-- For binary trees with a distinguished root leaf `ρ`, on any finite set of retained
leaves the maximum parsimony distance is bounded by the unrooted SPR distance of the
restrictions, in turn bounded by the rooted SPR distance. In particular the retained set
may be all leaves except `ρ`. Distances of unreachable pairs of trees are infinite. -/
theorem parsimony_rspr_bound (ρ : Y) (T U : UnrootedBinaryTree Y) (i : X ↪ Y) :
    (maximumParsimonyDistance (ofBinaryRestriction T i) (ofBinaryRestriction U i) : ℕ∞) ≤
      splitRegraftDistance (ofBinaryRestriction T i) (ofBinaryRestriction U i) ∧
    splitRegraftDistance (ofBinaryRestriction T i) (ofBinaryRestriction U i) ≤
      rsprDistExtended ρ T U := by
  refine ⟨(parsimony_spr_bound _ _).2, ?_⟩
  unfold rsprDistExtended
  split
  swap
  · exact le_top
  rename_i h
  have hr : RSPRReachIn ρ (rsprDist ρ T U) T U :=
    Nat.sInf_mem (s := {k | RSPRReachIn ρ k T U}) h
  obtain ⟨p, h0, hk, hp⟩ := hr
  apply iInf_le_of_le (rsprDist ρ T U)
  refine iInf_le_of_le ⟨fun j => ofBinaryRestriction (p j) i, congrArg (ofBinaryRestriction · i) h0,
    ?_, fun j => regraft_of_rspr (hp j) i⟩ le_rfl
  have he : F (p (Fin.last (rsprDist ρ T U))) = F U := by
    apply Subtype.ext
    rw [ofBinaryRestriction_id, ofBinaryRestriction_id, ← splitSet_eq_edgeSplits _ ρ,
      ← splitSet_eq_edgeSplits U ρ, splitSet, splitSet, clusterSet_eq_of_iso hk ρ]
  apply Subtype.ext
  ext B
  rw [mem_ofBinaryRestriction, mem_ofBinaryRestriction, he]

end Phylogenetics.ParsimonySplits
