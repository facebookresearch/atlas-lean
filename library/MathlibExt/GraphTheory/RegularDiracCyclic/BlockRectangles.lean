/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.GraphLimits.WeakRegularity
public import Mathlib.Combinatorics.SimpleGraph.Density

/-!
# Weak regularity in edge counts

The partition average of the adjacency kernel gives nonnegative cell weights. The resulting
block sum approximates the number of ordered edges in every rectangle.
-/

open Finset MathlibExt.Combinatorics.SimpleGraph.GraphLimits
namespace Finpartition

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem sum_inter_parts {M : Type*} [AddCommMonoid M] (P : Finpartition (univ : Finset V))
    (S : Finset V) (f : V → M) : ∑ x ∈ S, f x = ∑ C ∈ P.parts, ∑ x ∈ S ∩ C, f x := by
  have cover : P.parts.biUnion (fun C ↦ S ∩ C) = S := by
    ext x
    simp only [mem_biUnion, mem_inter]
    exact ⟨fun ⟨_, _, hx, _⟩ ↦ hx, fun hx ↦
      ⟨P.part x, P.part_mem.mpr (mem_univ x), hx, P.mem_part (mem_univ x)⟩⟩
  have hdis : (P.parts : Set (Finset V)).PairwiseDisjoint (fun C ↦ S ∩ C) :=
    fun _ hx _ hy hne ↦ (P.disjoint hx hy hne).mono inter_subset_right inter_subset_right
  conv_lhs => rw [← cover, sum_biUnion hdis]

/-- Summing the intersection sizes with all cells of a finite vertex partition recovers
the size of the original set. -/
public theorem sum_card_inter_parts (P : Finpartition (univ : Finset V)) (A : Finset V) :
    ∑ C ∈ P.parts, (A ∩ C).card = A.card := by
  simpa using (sum_inter_parts P A (fun _ ↦ 1 : V → ℕ)).symm

/-- The sum on a rectangle of the block kernel with the specified cell weights. -/
@[expose] public def blockRect (P : Finpartition (univ : Finset V)) (w : Finset V → Finset V → ℝ)
    (A B : Finset V) : ℝ := ∑ C ∈ P.parts, ∑ D ∈ P.parts,
      (((A ∩ C).card : ℝ) * ((B ∩ D).card : ℝ)) * w C D

private theorem step_rectangle (P : Finpartition (univ : Finset V)) (w : Finset V → Finset V → ℝ)
    (A B : Finset V) :
    (∑ x ∈ A, ∑ y ∈ B, w (P.part x) (P.part y)) = P.blockRect w A B := by
  rw [sum_inter_parts P A]
  apply sum_congr rfl
  intro C hC
  have one (x : V) (hx : x ∈ A ∩ C) : (∑ y ∈ B, w (P.part x) (P.part y)) =
      ∑ D ∈ P.parts, ((B ∩ D).card : ℝ) * w C D := by
    rw [P.part_eq_of_mem hC (mem_inter.mp hx).2, sum_inter_parts P B]
    apply sum_congr rfl
    intro D hD
    calc
      _ = ∑ _ ∈ B ∩ D, w C D :=
        sum_congr rfl fun y hy ↦ by rw [P.part_eq_of_mem hD (mem_inter.mp hy).2]
      _ = _ := by simp
  rw [sum_congr rfl one, sum_const, nsmul_eq_mul, mul_sum]
  apply sum_congr rfl
  intro D _
  ring

end Finpartition

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Frieze–Kannan regularity for unweighted graphs, with the error expressed in ordered edge
counts and with nonnegative cell weights. The parts need not have equal sizes. -/
public theorem exists_blockRect_approximation (G : SimpleGraph V) [DecidableRel G.Adj]
    {η : ℝ} (hη : 0 < η) (hm : 0 < Fintype.card V) :
    ∃ (P : Finpartition (univ : Finset V)) (w : Finset V → Finset V → ℝ),
      (P.parts.card : ℝ) ≤ (4 : ℝ) ^ (1 / η ^ 2) ∧ (∀ C D, 0 ≤ w C D) ∧
      ∀ A B, |((G.interedges A B).card : ℝ) - P.blockRect w A B| ≤
        η * (Fintype.card V : ℝ) ^ 2 := by
  let W := adjWeight G
  obtain ⟨P, hcount, hcut⟩ := exists_cutNorm_sub_partitionAverage_le W hη
  let w (C D : Finset V) := (∑ x ∈ C, ∑ y ∈ D, W s(x, y)) / ((C.card : ℝ) * D.card)
  have hw (C D) : 0 ≤ w C D := div_nonneg (sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦
    (adjWeight_mem_unitInterval G s(x, y)).1) (by positivity)
  refine ⟨P, w, hcount, hw, fun A B ↦ ?_⟩
  have counts : ((G.interedges A B).card : ℝ) = ∑ x ∈ A, ∑ y ∈ B, W s(x, y) := by
    rw [G.interedges_def, card_filter, sum_product]
    push_cast
    simp [W, adjWeight]
  have hnorm : kernelL2Norm W ≤ 1 := by
    apply Real.sqrt_le_one.mpr
    apply div_le_one_of_le₀ _ (by positivity)
    calc
      _ ≤ ∑ _x : V, ∑ _y : V, (1 : ℝ) := sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ by
        obtain ⟨hn, hl⟩ := adjWeight_mem_unitInterval G s(x, y)
        change (adjWeight G s(x, y)) ^ 2 ≤ 1
        nlinarith [mul_nonneg hn (sub_nonneg.mpr hl)]
      _ = _ := by simp [sq]
  have hnpos : 0 < (Fintype.card V : ℝ) := by exact_mod_cast hm
  have hcut' : cutMax (W - partitionAverage P W) ≤ η * (Fintype.card V : ℝ) ^ 2 := by
    apply (div_le_iff₀ (by positivity : 0 < (Fintype.card V : ℝ) ^ 2)).mp
    exact hcut.trans (by nlinarith only [mul_le_mul_of_nonneg_left hnorm hη.le])
  rw [counts, ← Finpartition.step_rectangle, ← sum_sub_distrib]
  simp only [← sum_sub_distrib]
  exact (abs_sum_sum_le_cutMax (W - partitionAverage P W) A B).trans hcut'

end SimpleGraph
