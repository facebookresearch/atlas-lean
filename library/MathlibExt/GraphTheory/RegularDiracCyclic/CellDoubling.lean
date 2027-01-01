/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RegularDiracCyclic.BlockRectangles

/-!
# Doubling a cell profile

Within each cell, double the number of selected vertices or take the whole cell. Approximate
half sampling in each cell bounds the total loss from capacity constraints.
-/

open Finset
namespace Finpartition

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A subset of a sample that occupies at most half of each cell, up to an additive error `h`,
can double its cell counts up to capacity, losing at most `h` vertices per cell. -/
public theorem exists_doubled_profile (P : Finpartition (univ : Finset V)) {A S : Finset V} {h : ℕ}
    (hAS : A ⊆ S) (hcell : ∀ C ∈ P.parts, 2 * (S ∩ C).card ≤ C.card + h) :
    ∃ X : Finset V, X.card ≤ 2 * A.card ∧ 2 * A.card ≤ X.card + P.parts.card * h ∧
      ∀ C ∈ P.parts, (X ∩ C).card ≤ 2 * (A ∩ C).card := by
  classical
  choose g hg hgcard using fun C : Finset V ↦ exists_subset_card_eq (s := C)
    (min_le_right (2 * (A ∩ C).card) C.card)
  let X := P.parts.biUnion g
  have exactCell (C : Finset V) (hc : C ∈ P.parts) : X ∩ C = g C := by
    ext v
    constructor
    · intro hv
      obtain ⟨hx, hvC⟩ := mem_inter.mp hv
      obtain ⟨D, hd, hvD⟩ := mem_biUnion.mp hx
      have eq := (P.part_eq_of_mem hd (hg D hvD)).symm.trans (P.part_eq_of_mem hc hvC)
      exact eq ▸ hvD
    · intro hv
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨C, hc, hv⟩, hg C hv⟩
  have leCell (C : Finset V) (hc : C ∈ P.parts) : (X ∩ C).card ≤ 2 * (A ∩ C).card := by
    rw [exactCell C hc, hgcard]
    exact min_le_left ..
  have lose (C : Finset V) (hc : C ∈ P.parts) : 2 * (A ∩ C).card ≤ (X ∩ C).card + h := by
    have hinc := card_le_card (inter_subset_inter hAS (Subset.rfl : C ⊆ C))
    have hcap := hcell C hc
    rw [exactCell C hc, hgcard]
    omega
  refine ⟨X, ?_, ?_, leCell⟩
  · rw [← P.sum_card_inter_parts X, ← P.sum_card_inter_parts A, mul_sum]
    exact sum_le_sum leCell
  · have hs := sum_le_sum lose
    simpa only [← mul_sum, P.sum_card_inter_parts, sum_add_distrib, sum_const, nsmul_eq_mul,
      Nat.cast_id]
      using hs

/-- Doubling each of two cell profiles at most quadruples a nonnegative block rectangle sum. -/
public theorem blockRect_le_four_mul (P : Finpartition (univ : Finset V))
    {w : Finset V → Finset V → ℝ}
    (hw : ∀ C D, 0 ≤ w C D) {X Y A B : Finset V}
    (hX : ∀ C ∈ P.parts, (X ∩ C).card ≤ 2 * (A ∩ C).card)
    (hY : ∀ C ∈ P.parts, (Y ∩ C).card ≤ 2 * (B ∩ C).card) :
    P.blockRect w X Y ≤ 4 * P.blockRect w A B := by
  simp only [blockRect, mul_sum]
  apply sum_le_sum
  intro C hC
  apply sum_le_sum
  intro D hD
  have ha : ((X ∩ C).card : ℝ) ≤ 2 * ((A ∩ C).card : ℝ) := by exact_mod_cast hX C hC
  have hb : ((Y ∩ D).card : ℝ) ≤ 2 * ((B ∩ D).card : ℝ) := by exact_mod_cast hY D hD
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul ha hb (by positivity) (by positivity)) (hw C D)
  linarith only [hh]

end Finpartition
