/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.UnrootedBinaryTreeCount
public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import Domains.Biology.ComputationalBiology.CherryDistribution

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic

/-!
# Proportion of trees sharing splits with a fixed tree

`WantedExt.Biology.ComputationalBiology.SharedSplitsWanted.IsNontrivialSplit` specifies
non-trivial split sides.
`WantedExt.Biology.ComputationalBiology.SharedSplitsWanted.sharedSplitCount` counts shared
non-trivial sides, and
`WantedExt.Biology.ComputationalBiology.SharedSplitsWanted.classesSharing` collects their
isomorphism classes.
`WantedExt.Biology.ComputationalBiology.SharedSplitsWanted.sharedSplitProportion` gives the
proportion under the uniform model on those classes.

## Main results

`WantedExt.Biology.ComputationalBiology.SharedSplitsWanted.sharedSplitProportion_bounds`
bounds this proportion for a pairwise compatible family of non-trivial sides away from a
reference leaf on at least three leaves, and makes it zero above the family's cardinality.

Sources: J. V. de Jong, J. C. McLeod and M. Steel, "Neighbourhoods of phylogenetic trees:
exact and asymptotic counts", arXiv:1508.03774 (2015), Section 3, "Shared Splits",
https://doi.org/10.48550/arXiv.1508.03774. Published version: SIAM Journal on Discrete
Mathematics 30 (2016) 2265–2287, https://doi.org/10.1137/15m1035070.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.SharedSplitsWanted

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open WantedExt.Biology.ComputationalBiology.CherryDistributionWanted
open scoped Nat

/-- A side `A` of taxa is a **non-trivial split** `A | Aᶜ` when both sides have at least two
leaves. -/
def IsNontrivialSplit (n : ℕ) (A : Finset (Fin n)) : Prop :=
  2 ≤ A.card ∧ 2 ≤ Aᶜ.card

/-- Decidability of `IsNontrivialSplit`, by unfolding to the decidable card bounds. -/
instance (n : ℕ) : DecidablePred (IsNontrivialSplit n) := fun A => by
  unfold IsNontrivialSplit
  infer_instance

/-- The number of non-trivial splits of `S₀` displayed by `T`: the non-trivial sides away from
the reference leaf `a` lying in both `S₀` and the cluster set of `T`. Each split is counted
once, by its side away from `a` (as in `Cslib.Bioinformatics.Phylogenetics.Splits.rfDist`). -/
noncomputable def sharedSplitCount (n : ℕ) (a : Fin n)
    (S₀ : Finset (Finset (Fin n))) (T : UnrootedBinaryTree (Fin n)) : ℕ :=
  ((S₀ ∩ clusterSet T a).filter (IsNontrivialSplit n)).card

/-- The isomorphism classes of trees on `n` taxa sharing at least `k` non-trivial splits
with `S₀`. -/
def classesSharing (n : ℕ) (a : Fin n) (S₀ : Finset (Finset (Fin n))) (k : ℕ) :
    Set (TreeClass n) :=
  {q | ∃ T : UnrootedBinaryTree (Fin n), Quot.mk _ T = q ∧ k ≤ sharedSplitCount n a S₀ T}

/-- `πₖ(S₀)`: the proportion of trees in `UB(n)` sharing at least `k` non-trivial splits with
`S₀`, under the uniform model on isomorphism classes. -/
noncomputable def sharedSplitProportion (n : ℕ) (a : Fin n)
    (S₀ : Finset (Finset (Fin n))) (k : ℕ) : ℝ :=
  (Nat.card (classesSharing n a S₀ k) : ℝ) / Nat.card (TreeClass n)

private theorem sharedSplitCount_le (n : ℕ) (a : Fin n)
    (S₀ : Finset (Finset (Fin n))) (T : UnrootedBinaryTree (Fin n)) :
    sharedSplitCount n a S₀ T ≤ S₀.card := by
  classical
  exact (Finset.card_filter_le _ _).trans
    (Finset.card_le_card Finset.inter_subset_left)

private theorem classesSharing_eq_empty (n : ℕ) (a : Fin n)
    (S₀ : Finset (Finset (Fin n))) (k : ℕ) (hk : S₀.card < k) :
    classesSharing n a S₀ k = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro q ⟨T, _, hT⟩
  exact (Nat.not_le_of_gt hk) (hT.trans (sharedSplitCount_le n a S₀ T))

private theorem sharedSplitProportion_eq_zero (n : ℕ) (a : Fin n)
    (S₀ : Finset (Finset (Fin n))) (k : ℕ) (hk : S₀.card < k) :
    sharedSplitProportion n a S₀ k = 0 := by
  simp [sharedSplitProportion, classesSharing_eq_empty n a S₀ k hk]

private def collapse (n : ℕ) (A : Finset (Fin n)) (b : Fin n)
    (C : Finset (Fin n)) : Finset (Fin n) :=
  C.image (fun x => if x ∈ A then b else x)
private theorem collapse_subset (n : ℕ) (A : Finset (Fin n)) (b : Fin n)
    {C D : Finset (Fin n)} (h : C ⊆ D) : collapse n A b C ⊆ collapse n A b D :=
  Finset.image_subset_image h
private theorem collapse_union (n : ℕ) (A : Finset (Fin n)) (b : Fin n)
    (C D : Finset (Fin n)) :
    collapse n A b (C ∪ D) = collapse n A b C ∪ collapse n A b D :=
  Finset.image_union _ _
private theorem collapse_disjoint (n : ℕ) (A : Finset (Fin n)) (b : Fin n)
    {C : Finset (Fin n)} (h : Disjoint C A) : collapse n A b C = C := by
  ext x
  constructor
  · rintro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    simpa only [ite_eq_right (Finset.disjoint_left.mp h hy)] using hy
  · intro hx
    exact Finset.mem_image.mpr ⟨x, hx, ite_eq_right (Finset.disjoint_left.mp h hx)⟩
private theorem collapse_inside (n : ℕ) (A : Finset (Fin n)) (b : Fin n)
    {C : Finset (Fin n)} (hC : C.Nonempty) (h : C ⊆ A) : collapse n A b C = {b} := by
  ext x
  simp only [collapse, Finset.mem_image, Finset.mem_singleton]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simp [h hy]
  · rintro rfl
    obtain ⟨y, hy⟩ := hC
    exact ⟨y, hy, by simp [h hy]⟩
private theorem collapse_contains (n : ℕ) (A : Finset (Fin n)) (b : Fin n)
    (hb : b ∈ A) {C : Finset (Fin n)} (h : A ⊆ C) :
    collapse n A b C = insert b (C \ A) := by
  ext x
  simp only [collapse, Finset.mem_image, Finset.mem_insert, Finset.mem_sdiff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    by_cases hyA : y ∈ A
    · simp [hyA]
    · simp [hyA, hy]
  · rintro (hxb | ⟨hx, hxA⟩)
    · exact ⟨b, h hb, by simp [hb, hxb]⟩
    · exact ⟨x, hx, by simp [hxA]⟩
private theorem collapse_nonempty (n : ℕ) (A : Finset (Fin n)) (b : Fin n)
    {C : Finset (Fin n)} (h : C.Nonempty) : (collapse n A b C).Nonempty :=
  h.image _
private theorem collapse_restore (n : ℕ) (A : Finset (Fin n)) (b : Fin n)
    (hb : b ∈ A) {C : Finset (Fin n)} (hlam : A ⊆ C ∨ Disjoint C A) :
    (if b ∈ collapse n A b C then collapse n A b C ∪ A else collapse n A b C) = C := by
  rcases hlam with hAC | hd
  · rw [collapse_contains n A b hb hAC]
    simp only [Finset.mem_insert_self, ↓reduceIte]
    rw [Finset.insert_union, Finset.sdiff_union_of_subset hAC, Finset.insert_eq_of_mem (hAC hb)]
  · rw [collapse_disjoint n A b hd]
    have hbC : b ∉ C := fun h => Finset.disjoint_left.mp hd h hb
    simp [hbC]
private theorem collapse_split_disjoint (n : ℕ) (A : Finset (Fin n)) (b : Fin n)
    (hb : b ∈ A) {D E : Finset (Fin n)} (hd : Disjoint D E)
    (hE : E.Nonempty)
    (hlD : D ⊆ A ∨ A ⊆ D ∨ Disjoint D A)
    (hlE : E ⊆ A ∨ A ⊆ E ∨ Disjoint E A)
    (hout : ¬ D ∪ E ⊆ A) :
    Disjoint (collapse n A b D) (collapse n A b E) := by
  by_cases hDA : Disjoint D A
  · by_cases hEA : Disjoint E A
    · simpa only [collapse_disjoint n A b hDA, collapse_disjoint n A b hEA] using hd
    · rcases hlE with hEA' | hAE | hEA'
      · rw [collapse_disjoint n A b hDA, collapse_inside n A b hE hEA']
        exact Finset.disjoint_singleton_right.mpr (fun h => Finset.disjoint_left.mp hDA h hb)
      · rw [collapse_disjoint n A b hDA, collapse_contains n A b hb hAE]
        apply Finset.disjoint_left.mpr
        intro x hx hx'
        rcases Finset.mem_insert.mp hx' with rfl | hx'
        · exact Finset.disjoint_left.mp hDA hx hb
        · exact Finset.disjoint_left.mp hd hx ((Finset.mem_sdiff.mp hx').1)
      · exact (hEA hEA').elim
  · have hEA : Disjoint E A := by
      rcases hlD with hDA' | hAD | hDA'
      · rcases hlE with hEA' | hAE | hEA'
        · exact (hout (Finset.union_subset hDA' hEA')).elim
        · have hdA : Disjoint D A := hd.mono_right hAE
          exact (hDA hdA).elim
        · exact hEA'
      · exact hd.symm.mono_right hAD
      · exact (hDA hDA').elim
    rw [collapse_disjoint n A b hEA]
    apply Finset.disjoint_right.mpr
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
    by_cases hyA : y ∈ A
    · rw [ite_eq_left hyA] at hx
      exact Finset.disjoint_left.mp hEA hx hb
    · rw [ite_eq_right hyA] at hx
      exact Finset.disjoint_left.mp hd hy hx
private theorem collapse_hierarchy (n : ℕ) (S A : Finset (Fin n)) (b : Fin n)
    (hb : b ∈ A) (H : Finset (Finset (Fin n))) (hH : IsBinaryHierarchy S H)
    (hA : A ∈ H) :
    IsBinaryHierarchy (collapse n A b S) (H.image (collapse n A b)) := by
  refine ⟨Finset.mem_image_of_mem _ hH.1, ?_, ?_, ?_, ?_⟩
  · rintro C hC
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hC
    exact ⟨collapse_nonempty n A b (hH.2.1 D hD).1,
      collapse_subset n A b (hH.2.1 D hD).2⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hsing : collapse n A b {y} = {if y ∈ A then b else y} := by
      simp [collapse]
    rw [← hsing]
    exact Finset.mem_image_of_mem _ (hH.2.2.1 y hy)
  · intro C hCm D hDm
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hCm
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hDm
    rcases hH.2.2.2.1 C hC D hD with h | h | h
    · exact Or.inl (collapse_subset n A b h)
    · exact Or.inr (Or.inl (collapse_subset n A b h))
    · by_cases hCA : C ⊆ A
      · rw [collapse_inside n A b (hH.2.1 C hC).1 hCA]
        by_cases hbD : b ∈ collapse n A b D
        · exact Or.inl (Finset.singleton_subset_iff.mpr hbD)
        · exact Or.inr (Or.inr (Finset.disjoint_singleton_left.mpr hbD))
      · by_cases hDA : D ⊆ A
        · rw [collapse_inside n A b (hH.2.1 D hD).1 hDA]
          by_cases hbC : b ∈ collapse n A b C
          · exact Or.inr (Or.inl (Finset.singleton_subset_iff.mpr hbC))
          · exact Or.inr (Or.inr (Finset.disjoint_singleton_right.mpr hbC))
        · have hout : ¬ C ∪ D ⊆ A := fun h' => hCA (Finset.subset_union_left.trans h')
          exact Or.inr (Or.inr (collapse_split_disjoint n A b hb h
            (hH.2.1 D hD).1 (hH.2.2.2.1 C hC A hA) (hH.2.2.2.1 D hD A hA) hout))
  · intro C hC hcard
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hC
    have hDcard : 1 < D.card := lt_of_lt_of_le hcard (Finset.card_image_le)
    have hDA : ¬ D ⊆ A := by
      intro hDA
      rw [collapse_inside n A b (hH.2.1 D hD).1 hDA] at hcard
      simp at hcard
    obtain ⟨E, hE, F, hF, hd, hu⟩ := hH.2.2.2.2 D hD hDcard
    refine ⟨collapse n A b E, Finset.mem_image_of_mem _ hE,
      collapse n A b F, Finset.mem_image_of_mem _ hF, ?_, ?_⟩
    · apply collapse_split_disjoint n A b hb hd (hH.2.1 F hF).1
        (hH.2.2.2.1 E hE A hA) (hH.2.2.2.1 F hF A hA)
      simpa only [hu] using hDA
    · rw [← collapse_union, hu]
private theorem collapse_outside_mem (n : ℕ) (A : Finset (Fin n)) (b : Fin n)
    (hb : b ∈ A) {C : Finset (Fin n)} {x : Fin n} (hx : x ∉ A) :
    x ∈ collapse n A b C ↔ x ∈ C := by
  constructor
  · intro h
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp h
    by_cases hyA : y ∈ A
    · have hbx : b = x := by simpa only [ite_eq_left hyA] using hxy
      exact (hx (hbx ▸ hb)).elim
    · have hyx : y = x := by simpa only [ite_eq_right hyA] using hxy
      exact hyx ▸ hy
  · intro h
    exact Finset.mem_image.mpr ⟨x, h, ite_eq_right hx⟩
private theorem collapse_not_inside (n : ℕ) (A : Finset (Fin n)) (b : Fin n)
    (hb : b ∈ A) {C : Finset (Fin n)} (h : ¬ C ⊆ A) :
    ¬ collapse n A b C ⊆ {b} := by
  intro h'
  have hCA : C ⊆ A := by
    intro x hx
    by_contra hxA
    have hxb := Finset.mem_singleton.mp (h' ((collapse_outside_mem n A b hb hxA).mpr hx))
    exact hxA (hxb ▸ hb)
  exact h hCA
private theorem collapse_hierarchy_injective (n : ℕ) (S A : Finset (Fin n)) (b : Fin n)
    (hb : b ∈ A) {H H' : Finset (Finset (Fin n))}
    (hH : IsBinaryHierarchy S H) (hH' : IsBinaryHierarchy S H')
    (hA : A ∈ H) (hA' : A ∈ H')
    (hinner : H.filter (· ⊆ A) = H'.filter (· ⊆ A))
    (houter : H.image (collapse n A b) = H'.image (collapse n A b)) : H = H' := by
  have hsub {H H' : Finset (Finset (Fin n))}
      (hH : IsBinaryHierarchy S H) (hH' : IsBinaryHierarchy S H')
      (hA : A ∈ H) (hA' : A ∈ H')
      (hinner : H.filter (· ⊆ A) = H'.filter (· ⊆ A))
      (houter : H.image (collapse n A b) = H'.image (collapse n A b)) : H ⊆ H' := by
    intro C hC
    by_cases hCA : C ⊆ A
    · have h : C ∈ H.filter (· ⊆ A) := Finset.mem_filter.mpr ⟨hC, hCA⟩
      rw [hinner] at h
      exact (Finset.mem_filter.mp h).1
    · have h := Finset.mem_image_of_mem (collapse n A b) hC
      rw [houter] at h
      obtain ⟨D, hD, he⟩ := Finset.mem_image.mp h
      have hDA : ¬ D ⊆ A := by
        intro hDA
        have hd := collapse_inside n A b (hH'.2.1 D hD).1 hDA
        rw [he] at hd
        exact collapse_not_inside n A b hb hCA (hd ▸ Finset.Subset.refl _)
      have hlamC : A ⊆ C ∨ Disjoint C A := by
        rcases hH.2.2.2.1 C hC A hA with h | h | h
        · exact (hCA h).elim
        · exact Or.inl h
        · exact Or.inr h
      have hlamD : A ⊆ D ∨ Disjoint D A := by
        rcases hH'.2.2.2.1 D hD A hA' with h | h | h
        · exact (hDA h).elim
        · exact Or.inl h
        · exact Or.inr h
      have hc := collapse_restore n A b hb hlamC
      have hd := collapse_restore n A b hb hlamD
      rw [he, hc] at hd
      exact hd ▸ hD
  exact Finset.Subset.antisymm (hsub hH hH' hA hA' hinner houter)
    (hsub hH' hH hA' hA hinner.symm houter.symm)
private theorem prescribed_card_le (n : ℕ) (S : Finset (Fin n))
    (hS : S.Nonempty) (F : Finset (Finset (Fin n)))
    (hF : ∀ C ∈ F, 2 ≤ C.card ∧ C ⊆ S ∧ C ≠ S)
    (hlam : ∀ C ∈ F, ∀ D ∈ F, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D) :
    F.card ≤ S.card - 2 := by
  obtain ⟨H, hH, hFH⟩ :=
    Cslib.Bioinformatics.Phylogenetics.Splits.exists_isBinaryHierarchy_superset hS
      (fun C hC => ⟨Finset.card_pos.mp (by have := (hF C hC).1; omega), (hF C hC).2.1⟩)
      hlam
  let B := S.image (fun x => ({x} : Finset (Fin n)))
  have hB : B ⊆ H := by
    intro C hC
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hC
    exact hH.2.2.1 x hx
  have hFB : Disjoint F B := by
    apply Finset.disjoint_left.mpr
    intro C hC hCB
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hCB
    have := (hF {x} hC).1
    simp at this
  by_cases hs : S.card = 1
  · apply Nat.le_trans _ (Nat.zero_le _)
    have hzero : F.card = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro C hC
      have h := Finset.card_le_card (hF C hC).2.1
      have := (hF C hC).1
      omega
    omega
  · have hSnot : S ∉ F ∪ B := by
      intro h
      rcases Finset.mem_union.mp h with h | h
      · exact (hF S h).2.2 rfl
      · obtain ⟨x, _, h⟩ := Finset.mem_image.mp h
        exact hs (by rw [← h]; simp)
    have hcB : B.card = S.card := Finset.card_image_of_injective _ (fun x y h => by
      simpa only [Finset.singleton_inj] using h)
    have hsub : insert S (F ∪ B) ⊆ H :=
      Finset.insert_subset_iff.mpr ⟨hH.1, Finset.union_subset hFH hB⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hSnot, Finset.card_union_of_disjoint hFB, hcB] at hc
    have := Cslib.Bioinformatics.Phylogenetics.Splits.IsBinaryHierarchy.card_add_one hH
    omega
private theorem collapse_injOn (n : ℕ) (A : Finset (Fin n)) (b : Fin n)
    (hb : b ∈ A) (F : Finset (Finset (Fin n)))
    (hF : ∀ C ∈ F, C.Nonempty ∧ ¬ C ⊆ A ∧ (A ⊆ C ∨ Disjoint C A)) :
    Set.InjOn (collapse n A b) F := by
  intro C hC D hD hCD
  have hc := collapse_restore n A b hb (hF C hC).2.2
  have hd := collapse_restore n A b hb (hF D hD).2.2
  rw [hCD, hd] at hc
  exact hc.symm
private theorem collapse_prescribed (n : ℕ) (S A : Finset (Fin n)) (b : Fin n)
    (hb : b ∈ A) (F : Finset (Finset (Fin n)))
    (hF : ∀ C ∈ F, 2 ≤ C.card ∧ C ⊆ S ∧ C ≠ S)
    (hlam : ∀ C ∈ F, ∀ D ∈ F, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D)
    (hA : A ∈ F) (hmin : ∀ C ∈ F, A.card ≤ C.card) :
    (∀ C ∈ (F.erase A).image (collapse n A b),
      2 ≤ C.card ∧ C ⊆ collapse n A b S ∧ C ≠ collapse n A b S) ∧
    (∀ C ∈ (F.erase A).image (collapse n A b),
      ∀ D ∈ (F.erase A).image (collapse n A b), C ⊆ D ∨ D ⊆ C ∨ Disjoint C D) ∧
    ((F.erase A).image (collapse n A b)).card = F.card - 1 := by
  have hproper (C : Finset (Fin n)) (hC : C ∈ F.erase A) :
      C.Nonempty ∧ ¬ C ⊆ A ∧ (A ⊆ C ∨ Disjoint C A) := by
    obtain ⟨hCA, hCF⟩ := Finset.mem_erase.mp hC
    have hnot : ¬ C ⊆ A := by
      intro h
      have heq := Finset.eq_of_subset_of_card_le h (hmin C hCF)
      exact hCA heq
    refine ⟨Finset.card_pos.mp (by have := (hF C hCF).1; omega), hnot, ?_⟩
    rcases hlam C hCF A hA with h | h | h
    · exact (hnot h).elim
    · exact Or.inl h
    · exact Or.inr h
  have hS : S.Nonempty := ⟨b, (hF A hA).2.1 hb⟩
  obtain ⟨H, hH, hFH⟩ :=
    Cslib.Bioinformatics.Phylogenetics.Splits.exists_isBinaryHierarchy_superset hS
      (fun C hC => ⟨Finset.card_pos.mp (by have := (hF C hC).1; omega), (hF C hC).2.1⟩)
      hlam
  have houter := collapse_hierarchy n S A b hb H hH (hFH hA)
  have hsub : (F.erase A).image (collapse n A b) ⊆ H.image (collapse n A b) :=
    Finset.image_subset_image (Finset.erase_subset _ _ |>.trans hFH)
  refine ⟨?_, fun C hC D hD => houter.2.2.2.1 C (hsub hC) D (hsub hD), ?_⟩
  · intro C hCm
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hCm
    obtain ⟨_, hCA, hlCA⟩ := hproper C hC
    have hCS := hF C (Finset.mem_of_mem_erase hC)
    refine ⟨?_, collapse_subset n A b hCS.2.1, ?_⟩
    · rcases hlCA with hAC | hd
      · rw [collapse_contains n A b hb hAC]
        have hout : (C \ A).Nonempty := Finset.sdiff_nonempty.mpr hCA
        have hbnot : b ∉ C \ A := by simp [hb]
        rw [Finset.card_insert_of_notMem hbnot]
        have := hout.card_pos
        omega
      · rw [collapse_disjoint n A b hd]
        exact hCS.1
    · intro he
      have hc := collapse_restore n A b hb hlCA
      have hs := collapse_restore n A b hb (Or.inl (hF A hA).2.1)
      rw [he, hs] at hc
      exact hCS.2.2 hc.symm
  · rw [Finset.card_image_of_injOn (collapse_injOn n A b hb (F.erase A) hproper),
      Finset.card_erase_of_mem hA]
private theorem constrained_card_collapse (n : ℕ) (S A : Finset (Fin n)) (b : Fin n)
    (hb : b ∈ A) (F : Finset (Finset (Fin n))) (hA : A ∈ F) :
    Nat.card {H : Finset (Finset (Fin n)) // IsBinaryHierarchy S H ∧ F ⊆ H} ≤
      Nat.card {H : Finset (Finset (Fin n)) // IsBinaryHierarchy A H} *
      Nat.card {H : Finset (Finset (Fin n)) //
        IsBinaryHierarchy (collapse n A b S) H ∧
          (F.erase A).image (collapse n A b) ⊆ H} := by
  let f : {H : Finset (Finset (Fin n)) // IsBinaryHierarchy S H ∧ F ⊆ H} →
      {H : Finset (Finset (Fin n)) // IsBinaryHierarchy A H} ×
      {H : Finset (Finset (Fin n)) // IsBinaryHierarchy (collapse n A b S) H ∧
        (F.erase A).image (collapse n A b) ⊆ H} := fun H =>
    (⟨H.1.filter (· ⊆ A), isBinaryHierarchy_filter H.2.1 (H.2.2 hA)⟩,
      ⟨H.1.image (collapse n A b), collapse_hierarchy n S A b hb H.1 H.2.1 (H.2.2 hA),
        Finset.image_subset_image ((Finset.erase_subset _ _).trans H.2.2)⟩)
  have hinj : Function.Injective f := by
    intro H H' he
    apply Subtype.ext
    apply collapse_hierarchy_injective n S A b hb H.2.1 H'.2.1 (H.2.2 hA) (H'.2.2 hA)
    · exact congrArg (fun z => z.1.1) he
    · exact congrArg (fun z => z.2.1) he
  simpa only [Nat.card_prod] using Nat.card_le_card_of_injective f hinj
private theorem odd_df_mul_le (p q : ℕ) :
    (2 * p + 1)‼ * (2 * q + 1)‼ ≤ (2 * (p + q) + 1)‼ := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [show 2 * (p + 1) + 1 = (2 * p + 1) + 2 by omega,
      Nat.doubleFactorial_add_two,
      show 2 * (p + 1 + q) + 1 = (2 * (p + q) + 1) + 2 by omega,
      Nat.doubleFactorial_add_two, Nat.mul_assoc]
    exact Nat.mul_le_mul (by omega) ih
private theorem constrained_card_bound (n : ℕ) (S : Finset (Fin n))
    (hS : S.Nonempty) (F : Finset (Finset (Fin n)))
    (hF : ∀ C ∈ F, 2 ≤ C.card ∧ C ⊆ S ∧ C ≠ S)
    (hlam : ∀ C ∈ F, ∀ D ∈ F, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D) :
    Nat.card {H : Finset (Finset (Fin n)) // IsBinaryHierarchy S H ∧ F ⊆ H} ≤
      (2 * (S.card - F.card) - 3)‼ := by
  suffices ∀ m (S : Finset (Fin n)) (F : Finset (Finset (Fin n))), S.card = m →
      S.Nonempty → (∀ C ∈ F, 2 ≤ C.card ∧ C ⊆ S ∧ C ≠ S) →
      (∀ C ∈ F, ∀ D ∈ F, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D) →
      Nat.card {H : Finset (Finset (Fin n)) // IsBinaryHierarchy S H ∧ F ⊆ H} ≤
        (2 * (S.card - F.card) - 3)‼ from this _ S F rfl hS hF hlam
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro S F hSm hS hF hlam
    by_cases hFE : F = ∅
    · subst F
      simpa only [Finset.empty_subset, and_true, Finset.card_empty, Nat.sub_zero] using
        (nat_card_binaryHierarchy S hS).le
    · obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image F Finset.card
        (Finset.nonempty_iff_ne_empty.mpr hFE)
      have hFA := hF A hA
      have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨b, hb⟩ := hAne
      let S' := collapse n A b S
      let F' := (F.erase A).image (collapse n A b)
      obtain ⟨hF', hlam', hF'card⟩ := collapse_prescribed n S A b hb F hF hlam hA hmin
      have hS' : S'.Nonempty := collapse_nonempty n A b hS
      have hS'card : S'.card = S.card - A.card + 1 := by
        change (collapse n A b S).card = _
        rw [collapse_contains n A b hb hFA.2.1,
          Finset.card_insert_of_notMem (by simp [hb]),
          Finset.card_sdiff_of_subset hFA.2.1]
      have hASlt : A.card < S.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hFA.2.1, hFA.2.2⟩)
      have hS'lt : S'.card < m := by omega
      have houter := ih S'.card hS'lt S' F' rfl hS' hF' hlam'
      have hcount := constrained_card_collapse n S A b hb F hA
      rw [nat_card_binaryHierarchy A ⟨b, hb⟩] at hcount
      have hF'le := prescribed_card_le n S' hS' F' hF' hlam'
      have hFpos : 0 < F.card := (Finset.nonempty_iff_ne_empty.mpr hFE).card_pos
      have hASle := Finset.card_le_card hFA.2.1
      have hq : 2 ≤ S'.card - F'.card := by
        have hS'ge : 2 ≤ S'.card := by omega
        omega
      have hp : 2 ≤ A.card := hFA.1
      have hmul := odd_df_mul_le (A.card - 2) (S'.card - F'.card - 2)
      have he1 : 2 * (A.card - 2) + 1 = 2 * A.card - 3 := by omega
      have he2 : 2 * (S'.card - F'.card - 2) + 1 =
          2 * (S'.card - F'.card) - 3 := by omega
      have he3 : 2 * (A.card - 2 + (S'.card - F'.card - 2)) + 1 =
          2 * (S.card - F.card) - 3 := by
        change F'.card = F.card - 1 at hF'card
        omega
      rw [he1, he2, he3] at hmul
      exact hcount.trans ((Nat.mul_le_mul_left _ houter).trans hmul)

private theorem desc_df_bound (k s : ℕ) (hks : k ≤ s) :
    2 ^ k * s.descFactorial k * (2 * (s - k) + 1)‼ ≤ (2 * s + 1)‼ := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    have hks' : k ≤ s := by omega
    rw [Nat.succ_descFactorial_succ, pow_succ,
      show 2 * (s + 1) + 1 = (2 * s + 1) + 2 by omega,
      Nat.doubleFactorial_add_two]
    have he : s + 1 - (k + 1) = s - k := by omega
    rw [he]
    calc
      2 ^ k * 2 * ((s + 1) * s.descFactorial k) * (2 * (s - k) + 1)‼ =
          (2 * (s + 1)) * (2 ^ k * s.descFactorial k * (2 * (s - k) + 1)‼) := by ring
      _ ≤ (2 * (s + 1)) * (2 * s + 1)‼ := Nat.mul_le_mul_left _ (ih s hks')
      _ ≤ (2 * s + 1 + 2) * (2 * s + 1)‼ := Nat.mul_le_mul_right _ (by omega)
private theorem choose_df_bound (s k : ℕ) (hks : k ≤ s) :
    (2 ^ k * k !) * s.choose k * (2 * (s - k) + 1)‼ ≤ (2 * s + 1)‼ := by
  rw [Nat.mul_assoc (2 ^ k), ← Nat.descFactorial_eq_factorial_mul_choose]
  exact desc_df_bound k s hks

private theorem sharing_hierarchy_card_bound (n : ℕ) (S : Finset (Fin n))
    (hS : S.Nonempty) (F : Finset (Finset (Fin n)))
    (hF : ∀ C ∈ F, 2 ≤ C.card ∧ C ⊆ S ∧ C ≠ S)
    (hlam : ∀ C ∈ F, ∀ D ∈ F, C ⊆ D ∨ D ⊆ C ∨ Disjoint C D) (k : ℕ) :
    Nat.card {H : Finset (Finset (Fin n)) //
      IsBinaryHierarchy S H ∧ k ≤ (F ∩ H).card} ≤
        F.card.choose k * (2 * (S.card - k) - 3)‼ := by
  classical
  have hw (H : {H : Finset (Finset (Fin n)) //
      IsBinaryHierarchy S H ∧ k ≤ (F ∩ H).card}) :
      ∃ R : {R : Finset (Finset (Fin n)) // R ∈ F.powersetCard k}, R.1 ⊆ H.1 := by
    obtain ⟨R, hR, hcard⟩ := Finset.exists_subset_card_eq H.2.2
    exact ⟨⟨R, Finset.mem_powersetCard.mpr ⟨hR.trans Finset.inter_subset_left, hcard⟩⟩,
      hR.trans Finset.inter_subset_right⟩
  let f : {H : Finset (Finset (Fin n)) // IsBinaryHierarchy S H ∧ k ≤ (F ∩ H).card} →
      Σ R : {R : Finset (Finset (Fin n)) // R ∈ F.powersetCard k},
        {H : Finset (Finset (Fin n)) // IsBinaryHierarchy S H ∧ R.1 ⊆ H} := fun H =>
    ⟨Classical.choose (hw H), ⟨H.1, H.2.1, Classical.choose_spec (hw H)⟩⟩
  have hinj : Function.Injective f := by
    intro H H' he
    exact Subtype.ext (congrArg (fun z => z.2.1) he)
  have hc := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_sigma] at hc
  apply hc.trans
  calc
    _ ≤ ∑ R : {R : Finset (Finset (Fin n)) // R ∈ F.powersetCard k},
        (2 * (S.card - k) - 3)‼ := by
      apply Finset.sum_le_sum
      intro R _
      obtain ⟨hRF, hRcard⟩ := Finset.mem_powersetCard.mp R.2
      simpa only [hRcard] using constrained_card_bound n S hS R.1
        (fun C hC => hF C (hRF hC)) (fun C hC D hD => hlam C (hRF hC) D (hRF hD))
    _ = _ := by simp [Finset.card_powersetCard]
private theorem classesSharing_card (n : ℕ) (a : Fin n)
    (F : Finset (Finset (Fin n))) (hF : ∀ C ∈ F, IsNontrivialSplit n C) (k : ℕ) :
    Nat.card (classesSharing n a F k) =
      Nat.card {H : Finset (Finset (Fin n)) //
        IsBinaryHierarchy (Finset.univ.erase a) H ∧ k ≤ (F ∩ H).card} := by
  classical
  let e := quotEquivHierarchy a
  have hfilter (H : Finset (Finset (Fin n))) :
      (F ∩ H).filter (IsNontrivialSplit n) = F ∩ H :=
    Finset.filter_eq_self.mpr fun C hC => hF C (Finset.mem_inter.mp hC).1
  have hp (q : TreeClass n) : q ∈ classesSharing n a F k ↔ k ≤ (F ∩ (e q).1).card := by
    constructor
    · rintro ⟨T, rfl, hT⟩
      change k ≤ (F ∩ clusterSet T a).card
      simpa only [sharedSplitCount, hfilter] using hT
    · induction q using Quot.ind with
      | mk T =>
        intro hT
        change k ≤ (F ∩ clusterSet T a).card at hT
        refine ⟨T, rfl, ?_⟩
        simpa only [sharedSplitCount, hfilter] using hT
  let e1 : classesSharing n a F k ≃
      {H : {H : Finset (Finset (Fin n)) // IsBinaryHierarchy (Finset.univ.erase a) H} //
        k ≤ (F ∩ H.1).card} := e.subtypeEquiv hp
  exact Nat.card_congr (e1.trans (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun H : Finset (Finset (Fin n)) => IsBinaryHierarchy (Finset.univ.erase a) H)
    (fun H => k ≤ (F ∩ H).card)))
/-- **Shared splits** (de Jong, McLeod and Steel 2015, Section 3, "Shared Splits"): for a fixed
split system `S₀` on `n ≥ 3` leaves — a pairwise compatible family of non-trivial sides away
from `a`, with `i₀ = S₀.card` — the proportion `πₖ(S₀)` of trees in `UB(n)` sharing at least
`k` non-trivial splits with `S₀` is at most `1 / (2 ^ k * k !)` for `1 ≤ k ≤ i₀`, and `0` for
`k > i₀`. The case `k = 1` gives the `1 / 2` bound.

Context, not part of the statement: such an `S₀` arises as the non-trivial splits of an
arbitrary (possibly non-binary) phylogenetic tree `T₀` with `i₀` internal edges; the binary case
is the instance `S₀ = (clusterSet T₀ a).filter (IsNontrivialSplit n)` with `i₀ = n - 3`.

Sources: arXiv:1508.03774, Section 3, "Shared Splits",
https://doi.org/10.48550/arXiv.1508.03774; SIAM Journal on Discrete Mathematics 30 (2016)
2265–2287, https://doi.org/10.1137/15m1035070. -/
public theorem sharedSplitProportion_bounds (n : ℕ) (hn : 3 ≤ n) (a : Fin n)
    (S₀ : Finset (Finset (Fin n)))
    (hcompat : ∀ C ∈ S₀, ∀ D ∈ S₀, Compatible C D)
    (hnontrivial : ∀ C ∈ S₀, IsNontrivialSplit n C)
    (haway : ∀ C ∈ S₀, a ∉ C) :
    (∀ k : ℕ, 1 ≤ k → k ≤ S₀.card →
      sharedSplitProportion n a S₀ k ≤ 1 / ((2 ^ k * k ! : ℕ) : ℝ)) ∧
      ∀ k : ℕ, S₀.card < k → sharedSplitProportion n a S₀ k = 0
    := by
  classical
  refine ⟨?_, fun k hk => sharedSplitProportion_eq_zero n a S₀ k hk⟩
  intro k _hkpos hk
  let S : Finset (Fin n) := Finset.univ.erase a
  have hScard : S.card = n - 1 := by simp [S]
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hF (C : Finset (Fin n)) (hC : C ∈ S₀) :
      2 ≤ C.card ∧ C ⊆ S ∧ C ≠ S := by
    refine ⟨(hnontrivial C hC).1, ?_, ?_⟩
    · intro x hx
      exact Finset.mem_erase.mpr ⟨fun h => haway C hC (h ▸ hx), Finset.mem_univ _⟩
    · intro hCS
      have hc : Cᶜ.card = 1 := by rw [hCS]; simp [S]
      have := (hnontrivial C hC).2
      omega
  have hlam (C : Finset (Fin n)) (hC : C ∈ S₀) (D : Finset (Fin n)) (hD : D ∈ S₀) :
      C ⊆ D ∨ D ⊆ C ∨ Disjoint C D :=
    (compatible_iff_nested_or_disjoint (haway C hC) (haway D hD)).mp (hcompat C hC D hD)
  have hFcard := prescribed_card_le n S hSne S₀ hF hlam
  have hkbound : k ≤ n - 3 := by omega
  have hc := sharing_hierarchy_card_bound n S hSne S₀ hF hlam k
  rw [← classesSharing_card n a S₀ hnontrivial k] at hc
  have hchoose : S₀.card.choose k ≤ (n - 3).choose k :=
    Nat.choose_le_choose k (by omega)
  have hc' : Nat.card (classesSharing n a S₀ k) ≤
      (n - 3).choose k * (2 * (n - 3 - k) + 1)‼ := by
    have he : 2 * (S.card - k) - 3 = 2 * (n - 3 - k) + 1 := by omega
    rw [he] at hc
    exact hc.trans (Nat.mul_le_mul_right _ hchoose)
  have hnum := choose_df_bound (n - 3) k hkbound
  have he : 2 * (n - 3) + 1 = 2 * n - 5 := by omega
  rw [he] at hnum
  have hbound : (2 ^ k * k !) * Nat.card (classesSharing n a S₀ k) ≤
      Nat.card (TreeClass n) := by
    rw [nat_card_unrootedBinaryTree n hn]
    exact (Nat.mul_le_mul_left _ hc').trans (by simpa only [Nat.mul_assoc] using hnum)
  have hd : 0 < (Nat.card (TreeClass n) : ℝ) := by
    rw [nat_card_unrootedBinaryTree n hn]
    exact_mod_cast Nat.doubleFactorial_pos (2 * n - 5)
  have hb : 0 < ((2 ^ k * k ! : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (pow_pos (by decide : 0 < (2 : ℕ)) k) (Nat.factorial_pos k)
  unfold sharedSplitProportion
  apply (div_le_div_iff₀ hd hb).mpr
  have hboundR : ((2 ^ k * k ! : ℕ) : ℝ) *
      (Nat.card (classesSharing n a S₀ k) : ℝ) ≤ Nat.card (TreeClass n) := by
    exact_mod_cast hbound
  simpa only [one_mul, mul_comm] using hboundR


end WantedExt.Biology.ComputationalBiology.SharedSplitsWanted
