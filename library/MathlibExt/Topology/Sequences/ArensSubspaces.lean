/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Sequences.Arens
import Mathlib.Tactic

/-! # Which subspaces of Arens' space are sequential? -/

public noncomputable section

open Set Filter TopologicalSpace Topology

namespace Arens

attribute [local instance] topology

local notation "S₂" => Option (ℕ × Option ℕ)
local notation "apex" => (none : S₂)
local notation "mid" => fun i : ℕ ↦ (some (i, none) : S₂)
local notation "leaf" => fun i k : ℕ ↦ (some (i, some k) : S₂)

private lemma sub_seq {X : Type*} [TopologicalSpace X] {U : Set X} (A : Set U) (z : U) :
    z ∈ seqClosure A ↔ z.val ∈ seqClosure (Subtype.val '' A) := by
  constructor
  · rintro ⟨a, ha, ht⟩; exact ⟨fun n ↦ (a n).val, fun n ↦ mem_image_of_mem _ (ha n),
      continuous_subtype_val.continuousAt.tendsto.comp ht⟩
  · rintro ⟨a, ha, ht⟩; choose b hb he using ha
    exact ⟨b, hb, tendsto_subtype_rng.mpr (ht.congr fun n ↦ (he n).symm)⟩

private def heavy (S : Set S₂) := {i : ℕ | (leaf i ⁻¹' S).Infinite}

private lemma hmono {S T : Set S₂} (h : S ⊆ T) : heavy S ⊆ heavy T :=
  fun _ hi ↦ (show Set.Infinite _ from hi).mono (preimage_mono h)

private lemma off_tip (B : Set S₂) {x : S₂} (hx : x ≠ apex) (h : x ∈ closure B) :
    x ∈ seqClosure B := by
  rw [(two_rounds B).1] at h
  rcases x with _ | ⟨i, _ | k⟩
  · contradiction
  · rcases ((sequential_membership _).2.1 _).mp h with hm | hr
    · exact hm
    · have he : leaf i ⁻¹' seqClosure B = leaf i ⁻¹' B :=
        ext fun n ↦ (sequential_membership B).1 i n
      exact ((sequential_membership B).2.1 _).mpr (.inr (he ▸ hr))
  · exact ((sequential_membership _).1 i k).mp h

-- Keep only the selected rows' leaves, never their centers or the apex.
private def leavesIn (U : Set S₂) (J : Set ℕ) := U ∩ {z | ∃ i ∈ J, ∃ k, z = leaf i k}

private lemma li_sub (U : Set S₂) (J : Set ℕ) : leavesIn U J ⊆ U := inter_subset_left
private lemma li_apex (U : Set S₂) (J : Set ℕ) : apex ∉ leavesIn U J := by simp [leavesIn]
private lemma li_mid (U : Set S₂) (J : Set ℕ) : mid ⁻¹' leavesIn U J = ∅ := by
  ext i; simp [leavesIn]
private lemma li_heavy (U : Set S₂) (J : Set ℕ) : heavy (leavesIn U J) = J ∩ heavy U := by
  ext i
  by_cases hi : i ∈ J
  · have he : leaf i ⁻¹' leavesIn U J = leaf i ⁻¹' U := by ext k; simp [leavesIn, hi]
    simp [heavy, he, hi]
  · have he : leaf i ⁻¹' leavesIn U J = ∅ := by ext k; simp [leavesIn, hi]
    simp [heavy, he, hi]

private lemma li_seq_apex (U : Set S₂) (J : Set ℕ) : apex ∉ seqClosure (leavesIn U J) := by
  rw [(sequential_membership _).2.2, li_mid]; simp [li_apex]

private lemma li_cl_apex (U : Set S₂) {J : Set ℕ} (hj : J.Infinite) (hs : J ⊆ heavy U) :
    apex ∈ closure (leavesIn U J) := by
  apply (two_rounds _).2.mpr; right
  change (mid ⁻¹' leavesIn U J ∪ heavy (leavesIn U J)).Infinite
  rwa [li_mid, empty_union, li_heavy, inter_eq_left.mpr hs]

/-- **Which subspaces of Arens' space are Fréchet–Urysohn?**

A subspace $T$ of the classical two-stage Arens space is Fréchet–Urysohn exactly when the
apex is absent or only finitely many rows contain infinitely many leaves of $T$. Row centers
need not be present. Here Fréchet–Urysohn means that in the topology of $T$ every closure
point of every subset is a limit of a sequence from that subset.

Source: Derived here from F. Lin and R. Shen,
[*On rectifiable spaces and paratopological groups*](https://arxiv.org/pdf/1110.0082v2) (2012),
Definition 2.3(2), p. 2, which specifies the Arens topology, not this classification. -/
theorem frechet_subspace_iff (T : Set S₂) : FrechetUrysohnSpace T ↔
    (apex ∈ T → {i : ℕ | (leaf i ⁻¹' T).Infinite}.Finite) := by
  constructor
  · intro h ht; by_contra hi
    let L := leavesIn T (heavy T)
    let A := (Subtype.val : T → S₂) ⁻¹' L
    have he : Subtype.val '' A = L := by
      rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.mpr (li_sub ..)]
    have hc : (⟨apex,ht⟩ : T) ∈ closure A := closure_subtype.mpr
      (he.symm ▸ li_cl_apex T (show (heavy T).Infinite from hi) Subset.rfl)
    have hs := (sub_seq A _).mp ((seqClosure_eq_closure A).symm ▸ hc)
    rw [he] at hs; exact li_seq_apex T _ hs
  · intro ht; constructor; intro A z hz
    let B : Set S₂ := Subtype.val '' A
    have hb : B ⊆ T := fun _ ⟨x, _, h⟩ ↦ h ▸ x.prop
    have hcl : z.val ∈ closure B := closure_subtype.mp hz
    apply (sub_seq A z).mpr
    by_cases he : z.val = apex
    · rw [he] at hcl ⊢
      rcases (two_rounds B).2.mp hcl with h | h
      · exact subset_seqClosure h
      · have sm : (heavy B).Finite := (ht (he ▸ z.prop)).subset (hmono hb)
        exact ((sequential_membership B).2.2).mpr (.inr (fun hf ↦ h (hf.union sm)))
    · exact off_tip B he hcl

/-- **Which subspaces of Arens' space are sequential?**

For a subspace $T$ containing the apex, count the rows with infinitely many leaves of $T$ but
with their center missing from $T$. The subspace is sequential if and only if this set of rows
is finite. Every subspace omitting the apex is sequential. Both closure and convergence are
understood in the subspace topology, not in the ambient space.

Source: Derived here from the classical Arens topology described by F. Lin and R. Shen,
[*On rectifiable spaces and paratopological groups*](https://arxiv.org/pdf/1110.0082v2) (2012),
Definition 2.3(2), p. 2. -/
theorem sequential_subspace_iff (T : Set S₂) : SequentialSpace T ↔
    (apex ∈ T → {i : ℕ | (leaf i ⁻¹' T).Infinite ∧ mid i ∉ T}.Finite) := by
  constructor
  · intro h ht; by_contra hi
    let J := {i : ℕ | (leaf i ⁻¹' T).Infinite ∧ mid i ∉ T}
    let L := leavesIn T J
    let A := (Subtype.val : T → S₂) ⁻¹' L
    have he : Subtype.val '' A = L := by
      rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.mpr (li_sub ..)]
    have hseq : IsSeqClosed A := by
      intro u z hu hz
      have hs := (sub_seq A z).mp ⟨u, hu, hz⟩
      rw [he] at hs; change z.val ∈ L
      obtain ⟨_ | ⟨i, _ | k⟩, hm⟩ := z
      · exact (li_seq_apex T J hs).elim
      · rcases ((sequential_membership L).2.1 i).mp hs with hh | hrow
        · exact hh
        · have hh : i ∈ heavy (leavesIn T J) := hrow
          rw [li_heavy] at hh; exact (hh.1.2 hm).elim
      · exact ((sequential_membership L).1 i k).mp hs
    have hc : (⟨apex,ht⟩ : T) ∈ closure A := closure_subtype.mpr
      (he.symm ▸ li_cl_apex T (show J.Infinite from hi) (fun _ hh ↦ hh.1))
    rw [hseq.isClosed.closure_eq] at hc; exact li_apex T J hc
  · intro ht; constructor; intro A hA; apply closure_subset_iff_isClosed.mp
    intro z hz; let B : Set S₂ := Subtype.val '' A
    have hb : B ⊆ T := fun _ ⟨x, _, h⟩ ↦ h ▸ x.prop
    have stable {x : S₂} (hx : x ∈ T) (hs : x ∈ seqClosure B) : x ∈ B := by
      have ha := (sub_seq A ⟨x,hx⟩).mpr hs
      rw [hA.seqClosure_eq] at ha; exact ⟨⟨x,hx⟩, ha, rfl⟩
    have hc : z.val ∈ closure B := closure_subtype.mp hz
    suffices h : z.val ∈ B by
      obtain ⟨u, hu, he⟩ := h; exact Subtype.ext he ▸ hu
    by_cases he : z.val = apex
    · rw [he] at hc ⊢
      have htip : apex ∈ T := he ▸ z.prop
      rcases (two_rounds B).2.mp hc with hh | hh
      · exact hh
      · apply stable htip; apply (sequential_membership B).2.2.mpr; right
        by_contra hf
        apply hh
        have sm := (not_infinite.mp hf).union (ht htip)
        apply sm.subset; rintro i (hi | hi)
        · exact .inl hi
        · by_cases hm : mid i ∈ T
          · exact .inl (stable hm (((sequential_membership B).2.1 i).mpr (.inr hi)))
          · exact .inr ⟨(hmono hb) hi, hm⟩
    · exact stable z.prop (off_tip B he hc)

end Arens
