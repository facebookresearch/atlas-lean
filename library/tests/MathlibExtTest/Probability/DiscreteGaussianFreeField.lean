/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DiscreteGFFGreenCovariance
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-! # A two-dimensional field pinned at both ends of a weighted path -/

open MeasureTheory ProbabilityTheory SimpleGraph
open WantedExt.Probability.DiscreteGaussianFreeField
open scoped Matrix

private abbrev G := pathGraph 4
private abbrev B : Finset (Fin 4) := {0, 3}
private abbrev I := Interior B
private def left : I := ⟨1, by decide⟩
private def right : I := ⟨2, by decide⟩

-- The successive conductances are 2, 3 and 5. Negative off-edge entries must not enter
-- either the quadratic form or the diagonal of the grounded matrix.
private def weight (i j : Fin 4) : ℝ :=
  if G.Adj i j then (if min i j = 0 then 2 else if min i j = 1 then 3 else 5) else -19

private lemma weight_symm (i j : Fin 4) (h : G.Adj i j) : weight i j = weight j i := by
  simp [weight, h, h.symm, min_comm i j]

private lemma weight_pos (i j : Fin 4) (h : G.Adj i j) : 0 < weight i j := by
  unfold weight; rw [ite_eq_left h]; split_ifs <;> norm_num

private lemma energy_exact (h : I → ℝ) :
    energy G weight (zeroExtension B h) =
      2 * h left ^ 2 + 3 * (h left - h right) ^ 2 + 5 * h right ^ 2 := by
  norm_num [energy, zeroExtension, G, B, weight, pathGraph_adj, Fin.sum_univ_four, left, right]
  ring

example :
    (dirichletLaplacian G weight B) left left = 5 ∧
    (dirichletLaplacian G weight B) left right = -3 ∧
    (dirichletLaplacian G weight B) right right = 8 ∧
    ∃ μ : Measure (I → ℝ), IsProbabilityMeasure μ ∧ IsGaussian μ ∧
      (∫ h, h ∂μ) = 0 ∧ HasGaussianLaw (zeroExtension B) μ ∧
      ∃ a : ℝ, 0 < a ∧ μ = volume.withDensity (fun h ↦ ENNReal.ofReal
        (a * Real.exp (-(2 * h left ^ 2 + 3 * (h left - h right) ^ 2 + 5 * h right ^ 2) / 2))) := by
  obtain ⟨_, _, _, _, μ, prob, gauss, _, mean, extGauss, _, _, _, a, ha, dens⟩ :=
    discreteGaussianFreeField G (connected_pathGraph_add_one 3) weight weight_symm weight_pos B
      ⟨0, by decide⟩ (by decide)
  refine ⟨?_, ?_, ?_, μ, prob, gauss, mean, extGauss, a, ha, ?_⟩
  · norm_num [dirichletLaplacian, Matrix.diagonal_apply, weight, left, G, pathGraph_adj,
      Fin.sum_univ_four]
  · norm_num [dirichletLaplacian, Matrix.diagonal_apply, weight, left, right, G, pathGraph_adj,
      Fin.sum_univ_four]
  · norm_num [dirichletLaplacian, Matrix.diagonal_apply, weight, right, G, pathGraph_adj,
      Fin.sum_univ_four]
  · simpa only [energy_exact] using dens

-- With both endpoints grounded, the Green matrix is [[8,3],[3,5]] / 31. In particular
-- the interior coordinates have a nonzero cross-covariance, not the edge weight or its inverse.
private lemma green_entries :
    let A := dirichletLaplacian G weight B
    A⁻¹ left left = 8 / 31 ∧ A⁻¹ left right = 3 / 31 ∧ A⁻¹ right right = 5 / 31 := by
  let K : Matrix I I ℝ := fun i j ↦
    (if i = left ∧ j = left then 8 else if i = right ∧ j = right then 5 else 3) / 31
  have casesI : ∀ i : I, i = left ∨ i = right := by decide
  have univI : (Finset.univ : Finset I) = {left, right} := by decide
  have ne : left ≠ right := by decide
  have hK : (dirichletLaplacian G weight B) * K = 1 := by
    ext i j
    rw [Matrix.mul_apply, univI, Finset.sum_insert (by simpa using ne), Finset.sum_singleton]
    rcases casesI i with rfl | rfl <;> rcases casesI j with rfl | rfl <;>
      norm_num [ne, ne.symm, K, dirichletLaplacian, Matrix.one_apply,
        Matrix.diagonal_apply, weight, left, right, G, pathGraph_adj, Fin.sum_univ_four]
  dsimp only; rw [Matrix.inv_eq_right_inv hK]; norm_num [K, ne, ne.symm]

example (μ : Measure (I → ℝ)) [IsProbabilityMeasure μ]
    (hμ : ∃ a : ℝ, 0 < a ∧ μ = volume.withDensity (fun h ↦ ENNReal.ofReal (a * Real.exp
      (-(2 * h left ^ 2 + 3 * (h left - h right) ^ 2 + 5 * h right ^ 2) / 2)))) :
    cov[fun h ↦ h left, fun h ↦ h left; μ] = 8 / 31 ∧
    cov[fun h ↦ h left, fun h ↦ h right; μ] = 3 / 31 ∧
    cov[fun h ↦ h right, fun h ↦ h right; μ] = 5 / 31 ∧
    (∫ t in Set.Ioi (0 : ℝ), NormedSpace.exp ((-t) • dirichletLaplacian G weight B) left right) =
      3 / 31 := by
  have cv := covariance_eq_green G (connected_pathGraph_add_one 3) weight weight_symm weight_pos B
    ⟨0, by decide⟩ μ (by simpa only [energy_exact] using hμ)
  obtain ⟨ll, lr, rr⟩ := green_entries
  exact ⟨(cv left left).1.trans ll, (cv left right).1.trans lr, (cv right right).1.trans rr,
    (cv left right).2.2.symm.trans ((cv left right).1.trans lr)⟩

-- The law supplied by the field construction on this graph is an actual witness.
example : ∃ μ : Measure (I → ℝ), IsProbabilityMeasure μ ∧
    cov[fun h ↦ h left, fun h ↦ h right; μ] = 3 / 31 := by
  obtain ⟨_, _, _, _, μ, hp, _, _, _, _, _, _, _, a, ha, dens⟩ :=
    discreteGaussianFreeField G (connected_pathGraph_add_one 3) weight weight_symm weight_pos B
      ⟨0, by decide⟩ (by decide)
  have cv := covariance_eq_green G (connected_pathGraph_add_one 3) weight weight_symm weight_pos B
    ⟨0, by decide⟩ μ ⟨a, ha, dens⟩ left right
  exact ⟨μ, hp, cv.1.trans green_entries.2.1⟩
