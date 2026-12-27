/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Chemistry.KagomeTightBinding

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kagome tight-binding tests

Nonzero hopping on the lattice with primitive vectors `(2, 0)` and `(-1, √3)`.
-/

@[expose] public section

namespace PhyslibExtTest.Chemistry.KagomeTightBinding

open WantedExt.Physics
open PhyslibExt.Chemistry.VariationalPerturbationHuckel
open scoped InnerProductSpace lp

private noncomputable def a₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
private noncomputable def a₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, Real.sqrt 3]

private lemma norm_a₁ : ‖a₁‖ = 2 := by
  rw [EuclideanSpace.norm_eq]
  norm_num [a₁, Fin.sum_univ_two]
  exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)

private lemma norm_a₂ : ‖a₂‖ = 2 := by
  rw [EuclideanSpace.norm_eq]
  norm_num [a₂, Fin.sum_univ_two, Real.sq_sqrt]
  exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)

private lemma angle_a₁_a₂ : InnerProductGeometry.angle a₁ a₂ = 2 * Real.pi / 3 := by
  have hi : ⟪a₁, a₂⟫_ℝ = -2 := by
    norm_num [EuclideanSpace.inner_eq_star_dotProduct, a₁, a₂, dotProduct, Fin.sum_univ_two]
  have hc : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 2 * Real.pi / 3 = 2 * (Real.pi / 3) by ring,
      Real.cos_two_mul, Real.cos_pi_div_three]
    norm_num
  rw [InnerProductGeometry.angle, norm_a₁, norm_a₂, hi]
  norm_num
  rw [← hc, Real.arccos_cos]
  · positivity
  · linarith [Real.pi_pos]

private lemma origin_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ kagomeSites a₁ a₂ :=
  Or.inl (Or.inl ⟨0, 0, by simp⟩)

private noncomputable def origin : kagomeSites a₁ a₂ := ⟨0, origin_mem⟩
private noncomputable def first : kagomeSites a₁ a₂ :=
  ⟨(2⁻¹ : ℝ) • a₁, Or.inl (Or.inr ⟨0, ⟨0, 0, by simp⟩, by simp⟩)⟩
private noncomputable def second : kagomeSites a₁ a₂ :=
  ⟨-(2⁻¹ : ℝ) • a₂, Or.inr ⟨0, ⟨0, 0, by simp⟩, by simp⟩⟩
private noncomputable def translated : kagomeSites a₁ a₂ :=
  ⟨a₁, Or.inl (Or.inl ⟨1, 0, by simp⟩)⟩

example : ((kagomeGraph 1 a₁ a₂).neighborSet origin).encard = 4 := by
  exact (kagome_tightBinding (ℓ := 1) (by norm_num) (by simpa using norm_a₁)
    (by simpa using norm_a₂) angle_a₁_a₂ 1).1.1 origin

example : ((kagomeGraph 1 a₁ a₂).neighborSet first).encard = 4 := by
  exact (kagome_tightBinding (ℓ := 1) (by norm_num) (by simpa using norm_a₁)
    (by simpa using norm_a₂) angle_a₁_a₂ 1).1.1 first

example : ((kagomeGraph 1 a₁ a₂).neighborSet second).encard = 4 := by
  exact (kagome_tightBinding (ℓ := 1) (by norm_num) (by simpa using norm_a₁)
    (by simpa using norm_a₂) angle_a₁_a₂ 1).1.1 second

private noncomputable def enumeration : Fin 4 → kagomeSites a₁ a₂ :=
  ![origin, first, second, translated]

private lemma enumeration_injective : Function.Injective enumeration := by
  intro i j h
  have hx := congrArg (fun v : kagomeSites a₁ a₂ => (v : EuclideanSpace ℝ (Fin 2)) 0) h
  fin_cases i <;> fin_cases j <;>
    norm_num [enumeration, origin, first, second, translated, a₁, a₂] at hx <;> rfl

private lemma origin_first_edge : (kagomeGraph 1 a₁ a₂).Adj origin first := by
  rw [kagomeGraph, SimpleGraph.fromRel_adj]
  have hne : origin ≠ first := by
    intro h
    have hx := congrArg (fun v : kagomeSites a₁ a₂ => (v : EuclideanSpace ℝ (Fin 2)) 0) h
    norm_num [origin, first, a₁] at hx
  refine ⟨hne, Or.inl ?_⟩
  norm_num [origin, first, a₁, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]

private lemma origin_second_edge : (kagomeGraph 1 a₁ a₂).Adj origin second := by
  rw [kagomeGraph, SimpleGraph.fromRel_adj]
  have hne : origin ≠ second := by
    intro h
    have hx := congrArg (fun v : kagomeSites a₁ a₂ => (v : EuclideanSpace ℝ (Fin 2)) 0) h
    norm_num [origin, second, a₂] at hx
  refine ⟨hne, Or.inl ?_⟩
  norm_num [origin, second, a₂, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  rw [abs_of_nonneg (Real.sqrt_nonneg 3)]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private lemma first_second_edge : (kagomeGraph 1 a₁ a₂).Adj first second := by
  rw [kagomeGraph, SimpleGraph.fromRel_adj]
  have hne : first ≠ second := by
    intro h
    have hx := congrArg (fun v : kagomeSites a₁ a₂ => (v : EuclideanSpace ℝ (Fin 2)) 0) h
    norm_num [first, second, a₁, a₂] at hx
  refine ⟨hne, Or.inl ?_⟩
  norm_num [first, second, a₁, a₂, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private lemma origin_translated_nonedge : ¬ (kagomeGraph 1 a₁ a₂).Adj origin translated := by
  intro h
  have hd := (SimpleGraph.fromRel_adj _ origin translated).mp h
  have hdist : dist (origin : EuclideanSpace ℝ (Fin 2)) translated = 2 := by
    simpa [origin, translated, dist_eq_norm] using norm_a₁
  rcases hd.2 with h | h
  · rw [hdist] at h
    norm_num at h
  · rw [dist_comm, hdist] at h
    norm_num at h

example : (kagomeGraph 1 a₁ a₂).IsNClique 3 {origin, first, second} :=
  SimpleGraph.is3Clique_triple_iff.mpr ⟨origin_first_edge, origin_second_edge, first_second_edge⟩

example : ∃! w, (kagomeGraph 1 a₁ a₂).Adj origin w ∧
    (kagomeGraph 1 a₁ a₂).Adj first w := by
  exact (kagome_tightBinding (ℓ := 1) (by norm_num) (by simpa using norm_a₁)
    (by simpa using norm_a₂) angle_a₁_a₂ 1).1.2.1 origin first origin_first_edge

example : {s : Finset (kagomeSites a₁ a₂) | first ∈ s ∧
    (kagomeGraph 1 a₁ a₂).IsNClique 3 s}.encard = 2 := by
  exact (kagome_tightBinding (ℓ := 1) (by norm_num) (by simpa using norm_a₁)
    (by simpa using norm_a₂) angle_a₁_a₂ 1).1.2.2 first

open Classical in
example : huckelMatrix 0 (-1) ((kagomeGraph 1 a₁ a₂).comap enumeration) 0 1 = -1 := by
  simp only [huckelMatrix, zero_smul, zero_add, Matrix.smul_apply, smul_eq_mul]
  rw [SimpleGraph.adjMatrix_apply]
  simp [SimpleGraph.comap_adj, enumeration, origin_first_edge]

open Classical in
example : huckelMatrix 0 (-1) ((kagomeGraph 1 a₁ a₂).comap enumeration) 1 2 = -1 := by
  simp only [huckelMatrix, zero_smul, zero_add, Matrix.smul_apply, smul_eq_mul]
  rw [SimpleGraph.adjMatrix_apply]
  simp [SimpleGraph.comap_adj, enumeration, first_second_edge]

open Classical in
example : huckelMatrix 0 (-1) ((kagomeGraph 1 a₁ a₂).comap enumeration) 0 0 = 0 := by
  simp [huckelMatrix, SimpleGraph.adjMatrix_apply]

open Classical in
example : huckelMatrix 0 (-1) ((kagomeGraph 1 a₁ a₂).comap enumeration) 0 3 = 0 := by
  simp only [huckelMatrix, zero_smul, zero_add, Matrix.smul_apply, smul_eq_mul]
  rw [SimpleGraph.adjMatrix_apply]
  simp [SimpleGraph.comap_adj, enumeration, origin_translated_nonedge]

open Classical in
example : ∃ H : ℓ²(kagomeSites a₁ a₂, ℂ) →L[ℂ] ℓ²(kagomeSites a₁ a₂, ℂ),
    IsSelfAdjoint H ∧
      ⟪lp.single 2 (enumeration 0) (1 : ℂ), H (lp.single 2 (enumeration 1) (1 : ℂ))⟫_ℂ = -1 ∧
      ⟪lp.single 2 (enumeration 0) (1 : ℂ), H (lp.single 2 (enumeration 0) (1 : ℂ))⟫_ℂ = 0 ∧
      ⟪lp.single 2 (enumeration 0) (1 : ℂ), H (lp.single 2 (enumeration 3) (1 : ℂ))⟫_ℂ = 0 := by
  obtain ⟨H, hself, _, hmatrix⟩ := (kagome_tightBinding (ℓ := 1) (by norm_num)
    (by simpa using norm_a₁) (by simpa using norm_a₂) angle_a₁_a₂ 1).2
  refine ⟨H, hself, ?_, ?_, ?_⟩
  · rw [hmatrix 4 enumeration enumeration_injective]
    simp only [huckelMatrix, zero_smul, zero_add, Matrix.smul_apply, smul_eq_mul]
    rw [SimpleGraph.adjMatrix_apply]
    simp [SimpleGraph.comap_adj, enumeration, origin_first_edge]
  · rw [hmatrix 4 enumeration enumeration_injective]
    simp [huckelMatrix, SimpleGraph.adjMatrix_apply]
  · rw [hmatrix 4 enumeration enumeration_injective]
    simp only [huckelMatrix, zero_smul, zero_add, Matrix.smul_apply, smul_eq_mul]
    rw [SimpleGraph.adjMatrix_apply]
    simp [SimpleGraph.comap_adj, enumeration, origin_translated_nonedge]

end PhyslibExtTest.Chemistry.KagomeTightBinding
