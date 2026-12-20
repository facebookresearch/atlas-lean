/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.RayleighVanDerPol
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Two-vertex synchronization examples

Two heterogeneous equilibria with nonzero synchronization error: one above the Lyapunov
threshold, the other with its virtual oscillators in the contraction box.
-/

open Domains.Biology.Neuroscience.RayleighVanDerPol
open SimpleGraph

noncomputable section

local notation "K₂" => (⊤ : SimpleGraph (Fin 2))

private def oscillators : Fin 2 → Parameters := ![⟨-1, 0, 1, 0⟩, ⟨-3, 0, 1, 2⟩]

private def profile : Fin 2 → ℝ × ℝ := ![(1, 2), (-1, -2)]

private def weights : QuadWeights := ⟨1, 1, 1, one_pos, one_pos, one_pos⟩

example : (K₂).Connected ∧ (∀ i, (oscillators i).γ = 1) ∧ (1 : ℝ) / 2 < 1 := by
  refine ⟨connected_top, ?_, by norm_num⟩
  intro i
  fin_cases i <;> rfl

example : IsAlgebraicConnectivity K₂ 2 := by
  have spec (r : ℝ) : r ∈ spectrum ℝ (degreeNormalizedLaplacian K₂) ↔
      (r - 1) * (r - 1) - 1 = 0 := by
    norm_num [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, Matrix.algebraMap_eq_diagonal,
      Matrix.det_fin_two, Matrix.diagonal_apply, degreeNormalizedLaplacian, lapMatrix,
      degMatrix, adjMatrix_apply]
  refine ⟨⟨by norm_num, (spec 2).mpr (by norm_num)⟩, ?_⟩
  rintro r ⟨hr, heig⟩
  have eq := (spec r).mp heig
  nlinarith

example : degreeNormalizedLaplacian (⊤ : SimpleGraph (Fin 3)) 0 1 = -(1 / 2 : ℝ) := by
  norm_num [degreeNormalizedLaplacian, lapMatrix, degMatrix, adjMatrix_apply]

example : weights.margin 1 2 1 = 1 ∧ weights.margin 1 2 (1 / 2) = 0 ∧
    weights.errorBound 2 12 1 2 1 = Real.sqrt 2 * 12 := by
  norm_num [QuadWeights.errorBound, QuadWeights.margin, weights]

example : diffusiveCoupling K₂ 1 profile 0 = (-2, -4) := by
  norm_num [diffusiveCoupling, profile, neighborFinset_top,
    show ({0}ᶜ : Finset (Fin 2)) = {1} by decide, Prod.ext_iff]

example : IsIntegralCurveOn (fun _ => profile) (fun _ => fullStateField K₂ oscillators 1)
    (Set.Ici 0) := by
  have h : fullStateField K₂ oscillators 1 profile = 0 := by
    funext i
    fin_cases i <;>
      norm_num [fullStateField, hkbField, diffusiveCoupling, oscillators, profile,
        neighborFinset_top, show ({0}ᶜ : Finset (Fin 2)) = {1} by decide,
        show ({1}ᶜ : Finset (Fin 2)) = {0} by decide, Prod.ext_iff]
  intro t _
  simp only [h]
  exact hasDerivWithinAt_const t _ profile

example : IsComponentSupremum (fun _ => profile) Prod.fst 1 ∧
    IsComponentSupremum (fun _ => profile) Prod.snd 2 := by
  have ht : ∃ t : ℝ, 0 ≤ t := ⟨0, le_rfl⟩
  norm_num [IsComponentSupremum, profile, Fin.exists_fin_two, ht, Set.ofPred_eq_eq_singleton,
    isLUB_singleton]

example : heterogeneityBound oscillators 1 2 = 12 := by
  norm_num [heterogeneityBound, oscillators, Finset.univ_fin2, Finset.sup'_insert]

example : synchronizationError profile = Real.sqrt 10 := by
  norm_num [synchronizationError, profile, Fintype.expect_eq_sum_div_card, Fin.sum_univ_two]

example : IsSynchronizedWithin (fun _ => ![(2, 4), (0, 0)]) (Real.sqrt 10) := by
  refine ⟨Real.sqrt_pos.mpr (by norm_num), 0, le_rfl, fun _ _ => ?_⟩
  norm_num [synchronizationError, Fintype.expect_eq_sum_div_card, Fin.sum_univ_two]

example : ¬IsSynchronizedWithin (fun _ => profile) 0 := by
  simp [IsSynchronizedWithin]

example : BoundedSynchronization (fun _ => profile) := by
  refine ⟨Real.sqrt 10, Real.sqrt_pos.mpr (by norm_num), 0, le_rfl, fun _ _ => ?_⟩
  norm_num [synchronizationError, profile, Fintype.expect_eq_sum_div_card, Fin.sum_univ_two]

-- Substitution of any node state into its driven virtual field recovers the network field.
example {ι : Type*} [Fintype ι] [DecidableEq ι] (θ : ι → Parameters)
    (c : ℝ) (x : ℝ → ι → ℝ × ℝ) (t : ℝ) (i : ι) :
    virtualField θ c x i t (x t i) = fullStateField ⊤ θ c (x t) i := by
  have : Nonempty ι := ⟨i⟩
  unfold virtualField fullStateField diffusiveCoupling
  rw [← card_neighborFinset_eq_degree, neighborFinset_top, Finset.compl_singleton,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Nat.cast_sub Fintype.card_pos, Nat.cast_one,
    Finset.sum_erase _ (f := fun j => x t j - x t i) (sub_self (x t i))]
  simp [hkbField]

private def boxOscillators : Fin 2 → Parameters :=
  ![⟨-1 / 4, 1, -1 / 4, 0⟩, ⟨3 / 8, 1, 3 / 4, 1 / 2⟩]

private def boxProfile : Fin 2 → ℝ × ℝ := ![(2, 1 / 2), (0, -1 / 2)]

example : synchronizationError boxProfile = Real.sqrt (5 / 2) := by
  norm_num [synchronizationError, boxProfile, Fintype.expect_eq_sum_div_card, Fin.sum_univ_two]

example : let avg := meanParameters boxOscillators
          let N := (Fintype.card (Fin 2) : ℝ)
          0 < avg.α ∧ 0 < avg.β ∧ 0 < (1 / 4 : ℝ) ∧
            (N - 1) / N * (2 * avg.α * 2 * (1 / 2) + avg.ω ^ 2 + avg.γ) < 1 / 4 ∧
            1 / 4 < (N - 1) / N := by
  norm_num [meanParameters, boxOscillators, Fintype.expect_eq_sum_div_card, Fin.sum_univ_two]

example : IsIntegralCurveOn (fun _ => boxProfile)
    (fun _ => fullStateField K₂ boxOscillators (1 / 4)) (Set.Ici 0) := by
  have h : fullStateField K₂ boxOscillators (1 / 4) boxProfile = 0 := by
    funext i
    fin_cases i <;>
      norm_num [fullStateField, hkbField, diffusiveCoupling, boxOscillators, boxProfile,
        neighborFinset_top, show ({0}ᶜ : Finset (Fin 2)) = {1} by decide,
        show ({1}ᶜ : Finset (Fin 2)) = {0} by decide, Prod.ext_iff]
  intro t _
  simp only [h]
  exact hasDerivWithinAt_const t _ boxProfile

example (i : Fin 2) : ∃ z : ℝ → ℝ × ℝ, z 0 = boxProfile i ∧
    IsIntegralCurveOn z (virtualField boxOscillators (1 / 4) (fun _ => boxProfile) i)
      (Set.Ici 0) ∧ ∀ t ≥ (0 : ℝ), |(z t).1| ≤ 2 ∧ |(z t).2| ≤ 1 / 2 := by
  refine ⟨fun _ => boxProfile i, rfl, ?_, fun _ _ => ?_⟩
  · intro t _
    have h : virtualField boxOscillators (1 / 4) (fun _ => boxProfile) i t (boxProfile i) = 0 := by
      fin_cases i <;>
        norm_num [virtualField, meanParameters, hkbField, boxOscillators, boxProfile,
          Fintype.expect_eq_sum_div_card, Fin.sum_univ_two, Prod.ext_iff]
    rw [h]
    exact hasDerivWithinAt_const t _ (boxProfile i)
  · fin_cases i <;> norm_num [boxProfile]

end
