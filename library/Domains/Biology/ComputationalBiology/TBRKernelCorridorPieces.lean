/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TBRKernelCorridor

/-!
# Regrouping pieces along two corridors

Split the parts of a forest by the two exterior sides of each corridor. Attach the
interior leaves to the piece at the common tip. No new part is needed for those leaves.
-/

@[expose] public section

namespace WantedExt.Biology.TBRKernelWanted.Kernel

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open MetaMathlibExt.Complexity.NPComplete.TBRDistance
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted

variable {X : Type} [Fintype X] [DecidableEq X] {T T' : UnrootedBinaryTree X}
  {x d w v a b : X} {A B D E K L R M N : Finset X} {P : Finset (Finset X)}

omit [Fintype X] in
theorem attach_comm (d w v : X) (A : Finset X) : attach d w v A = attach w d v A := by
  unfold attach
  split_ifs <;> simp [Finset.insert_comm d w]

omit [Fintype X] in
theorem subset_attach (d w v : X) (A : Finset X) : A ⊆ attach d w v A := by
  unfold attach
  split_ifs
  · exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  · exact le_rfl

omit [Fintype X] in
theorem mem_corridor_piece : A ∈ P.biUnion (zonePieces L R M N) ↔
    ∃ B ∈ P, ∃ p : Bool × Bool, A.Nonempty ∧ B ∩ zone L R M N p = A := by
  simp only [Finset.mem_biUnion, zonePieces, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨B, hb, p, hn, rfl⟩
    exact ⟨B, hb, p, hn, rfl⟩
  · rintro ⟨B, hb, p, hn, rfl⟩
    exact ⟨B, hb, p, hn, rfl⟩

omit [Fintype X] in
theorem piece_sides (ha : A ∈ P.biUnion (zonePieces L R M N)) :
    (A ⊆ L ∨ A ⊆ R) ∧ (A ⊆ M ∨ A ⊆ N) := by
  obtain ⟨B, _, ⟨i, j⟩, _, rfl⟩ := mem_corridor_piece.mp ha
  have h₁ : B ∩ zone L R M N (i, j) ⊆ if i then L else R :=
    Finset.inter_subset_right.trans Finset.inter_subset_left
  have h₂ : B ∩ zone L R M N (i, j) ⊆ if j then M else N :=
    Finset.inter_subset_right.trans Finset.inter_subset_right
  constructor
  · cases i
    · exact .inr h₁
    · exact .inl h₁
  · cases j
    · exact .inr h₂
    · exact .inl h₂

theorem Corridor.pieces_sep (h : Corridor T x d w v L R) (h' : Corridor T' x w d v M N)
    (hp : IsForestFamilyOff T T' x P) (ha : A ∈ P.biUnion (zonePieces L R M N))
    (hb : B ∈ P.biUnion (zonePieces L R M N)) (hne : A ≠ B) :
    Separates T A B ∧ Separates T' A B := by
  obtain ⟨U, hu, i, hn, rfl⟩ := mem_corridor_piece.mp ha
  obtain ⟨V, hv, j, hm, rfl⟩ := mem_corridor_piece.mp hb
  by_cases he : U = V
  · subst V
    have hag := hp.agree U hu
    by_cases he₁ : i.1 = j.1
    · have he₂ : i.2 ≠ j.2 := fun e => hne (by rw [Prod.ext he₁ e])
      have hs := sep_sides (show ChainCond T' M from fun _ _ => h'.near).separate h'.far.separate
        h'.disj he₂ hn hm (Finset.inter_subset_right.trans Finset.inter_subset_right)
          (Finset.inter_subset_right.trans Finset.inter_subset_right)
      exact ⟨separates_of_agree hag Finset.inter_subset_left Finset.inter_subset_left
        (separates_disjoint hs) hn hm hs, hs⟩
    · have hs := sep_sides (show ChainCond T L from fun _ _ => h.near).separate h.far.separate
        h.disj he₁ hn hm (Finset.inter_subset_right.trans Finset.inter_subset_left)
          (Finset.inter_subset_right.trans Finset.inter_subset_left)
      exact ⟨hs, separates_of_agree hag.symm Finset.inter_subset_left Finset.inter_subset_left
        (separates_disjoint hs) hn hm hs⟩
  · obtain ⟨h₁, h₂⟩ := hp.sep U hu V hv he
    exact ⟨h₁.mono Finset.inter_subset_left Finset.inter_subset_left,
      h₂.mono Finset.inter_subset_left Finset.inter_subset_left⟩

theorem Corridor.regroup (h : Corridor T x d w v L R) (h' : Corridor T' x w d v M N)
    (hp : IsForestFamilyOff T T' x P) (hc : P.sum (zoneCount L R M N) ≤ P.card) :
    Uncross T T' x P Nᶜ := by
  let Q := P.biUnion (zonePieces L R M N)
  let V := Q.image (attach d w v)
  have hcard : V.card ≤ P.card := by
    have hq : Q.card ≤ P.sum (zoneCount L R M N) :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun A _ => card_zonePieces_le A)
    exact Finset.card_image_le.trans (hq.trans hc)
  have hcov : ∀ z, z ≠ x → z ≠ d → z ≠ w → ∃ D ∈ Q, z ∈ D := by
    intro z hx hd hw
    obtain ⟨D, hD, hz⟩ := hp.cover z hx
    have hs := h.cover z hx hd hw
    have hs' := h'.cover z hx hw hd
    let p : Bool × Bool := (decide (z ∈ L), decide (z ∈ M))
    have hz' : z ∈ zone L R M N p := by
      refine Finset.mem_inter.mpr ⟨?_, ?_⟩
      · by_cases h₀ : z ∈ L <;> simp [p, h₀, hs.resolve_left]
      · by_cases h₀ : z ∈ M <;> simp [p, h₀, hs'.resolve_left]
    have he := Finset.mem_inter.mpr ⟨hz, hz'⟩
    exact ⟨_, mem_corridor_piece.mpr ⟨D, hD, p, ⟨z, he⟩, rfl⟩, he⟩
  obtain ⟨C, hC, hv⟩ := hcov v (fun e => h.xdL (e ▸ h.tip))
    (fun e => h.dL (e ▸ h.tip)) (fun e => h.wL (e ▸ h.tip))
  have hn : ∀ A ∈ Q, A.Nonempty := by
    intro A ha
    obtain ⟨_, _, _, hne, _⟩ := mem_corridor_piece.mp ha
    exact hne
  refine uncross_replace hp (U := P) (V := V) le_rfl hcard ?_ ?_ ?_ ?_ ?_
    (fun _ _ _ he hn => (hn he).elim) (fun _ he hn => (hn he).elim) ?_
  · intro B hb z hz
    by_cases he : z = d ∨ z = w
    · refine ⟨_, Finset.mem_image_of_mem _ hC, ?_⟩
      rcases he with rfl | rfl <;> simp [attach, hv]
    obtain ⟨D, hD, hzD⟩ := hcov z (fun e => hp.notMem B hb (e ▸ hz))
      (fun e => he (.inl e)) (fun e => he (.inr e))
    exact ⟨_, Finset.mem_image_of_mem _ hD, subset_attach _ _ _ _ hzD⟩
  · intro A ha
    obtain ⟨B, hb, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨D, hd, _, _, rfl⟩ := mem_corridor_piece.mp hb
    unfold attach
    split_ifs <;> simp [h.xd, h.xw, hp.notMem D hd]
  · intro A ha
    obtain ⟨B, hb, rfl⟩ := Finset.mem_image.mp ha
    exact (hn B hb).mono (subset_attach _ _ _ _)
  · intro A ha
    obtain ⟨B, hb, rfl⟩ := Finset.mem_image.mp ha
    refine h.agree h' (piece_sides hb).1 (piece_sides hb).2 ?_
    obtain ⟨D, hd, _, _, rfl⟩ := mem_corridor_piece.mp hb
    exact (hp.agree D hd).mono Finset.inter_subset_left
  · intro A ha B hb hne
    obtain ⟨U, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨W, hw, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hs, hs'⟩ := h.pieces_sep h' hp hu hw (fun e => hne (by rw [e]))
    refine ⟨h.separate_attach (piece_sides hu).1 (piece_sides hw).1 (hn _ hu) (hn _ hw) hs, ?_⟩
    rw [attach_comm d w v U, attach_comm d w v W]
    exact h'.separate_attach (piece_sides hu).2 (piece_sides hw).2 (hn _ hu) (hn _ hw) hs'
  · intro A ha hcr
    obtain ⟨B, hb, rfl⟩ := Finset.mem_image.mp ha
    rcases (piece_sides hb).2 with hm | hm
    · apply hcr.2
      have hs : B ⊆ Nᶜ := fun _ hz => Finset.mem_compl.mpr (Finset.disjoint_left.mp h'.disj (hm hz))
      unfold attach
      split_ifs
      · exact Finset.insert_subset (Finset.mem_compl.mpr h'.wR)
          (Finset.insert_subset (Finset.mem_compl.mpr h'.dR) hs)
      · exact hs
    · have hv' : v ∉ B := fun he => Finset.disjoint_left.mp h'.disj h'.tip (hm he)
      obtain ⟨z, hz⟩ := hcr.1
      rw [attach, ite_eq_right hv', Finset.mem_inter] at hz
      exact Finset.mem_compl.mp hz.2 (hm hz.1)

end WantedExt.Biology.TBRKernelWanted.Kernel
