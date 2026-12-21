/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.PDE.Caccioppoli

/-! # The unit-width interior estimate for weakly harmonic functions -/

open MeasureTheory Metric Set
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

example (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (E n)) (u : E n → ℝ) (D : Fin n → E n → ℝ)
    (c : E n), IsOpen U → closedBall c 2 ⊆ U → MemH1On U u →
    IsWeakSolutionOn U laplacianCoeff 0 0 0 u →
    (∀ i, MemLp (D i) 2 (volume.restrict U) ∧ IsWeakPartialDerivOn U i u (D i)) →
    (∫ x in ball c 1, ∑ i, (D i x) ^ 2) ≤ C * ∫ x in ball c 2, (u x) ^ 2 := by
  obtain ⟨C, hC, h⟩ := caccioppoli_energy_inequality n 1
  refine ⟨C, hC, fun U u D c hU hball hu hsol hD => ?_⟩
  have hsym : (fun i j (x : E n) => laplacianCoeff j i x) = laplacianCoeff := by
    funext i j x
    simp only [laplacianCoeff, eq_comm]
  have hbound : ∀ᵐ x ∂volume.restrict U, ∀ i j, |laplacianCoeff i j x| ≤ 1 :=
    .of_forall fun x i j => by simp only [laplacianCoeff]; split_ifs <;> norm_num
  have he := h 1 1 one_pos le_rfl (by norm_num) U hU laplacianCoeff
    (fun i j => memLp_top_const _) (.of_forall laplacianCoeff_uniformlyElliptic) hbound
    u hu (by rwa [hsym]) D hD c 1 2 one_pos (by norm_num)
    (by rw [closure_ball _ (by norm_num : (2 : ℝ) ≠ 0)]; exact isCompact_closedBall c 2)
    (by rwa [closure_ball _ (by norm_num : (2 : ℝ) ≠ 0)]) 0
  norm_num at he
  exact he
