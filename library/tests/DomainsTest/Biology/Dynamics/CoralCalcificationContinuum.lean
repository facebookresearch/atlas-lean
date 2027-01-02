/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.CoralCalcificationContinuum
import Mathlib.Tactic.NormNum

/-!
# Tests for the continuum coral-calcification model

Check the unbranched case, the sign and size of the two-branch coupling, the rescaled
system with distinct diffusion rates, the bicarbonate convention and the deposition orderings.
-/

@[expose] public section

namespace DomainsTest.Biology.CoralCalcificationContinuum

open Metric Matrix Set
open WantedExt.Biology.CoralCalcificationWanted
open WantedExt.Biology.CoralCalcificationContinuumWanted

example (u : ℚ_[2] → ℝ) (hu : IsUnitBallTestFunction 2 u) :
    vladimirovBar 2 1 u 0 = vladimirovUnitBall 2 1 u 0 :=
  vladimirovBar_eq_vladimirovUnitBall 2 one_pos hu.1 hu.2 (mem_closedBall_self zero_le_one)

example {z u s v w : ℝ → ℝ} (h : IsMassActionSolution 1 2 z u s v w) (hs : s 0 = 0) :
    z 1 = z 0 - s 1 ∧ HasDerivWithinAt w (2 * v 1 * (v 1 - u 1 + (u 0 - v 0)) ^ 2) (Ici 0) 1 :=
  ⟨(h.conservation hs 1 zero_le_one).1, (h.reduced hs 1 zero_le_one).2.2⟩

example {z u s v w : ℝ → ℝ} (h : IsStoichiometricSolution 1 2 z u s v w) (hs : s 0 = 0) :
    HasDerivWithinAt w (8 * v 1 * (v 1 - u 1 + (u 0 - v 0)) ^ 2) (Ici 0) 1 := by
  have hw := (h.reduced hs 1 zero_le_one).2.2.2.2
  norm_num at hw
  exact hw

example {k₁ water d₁ u₀ v₀ : ℝ} (hk : 0 < k₁) (hw : 0 < water) (hd : 0 < d₁)
    (h : u₀ < v₀) : (u₀ - v₀) * (k₁ * water) / d₁ < 0 :=
  div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr h) (mul_pos hk hw)) hd

example {u v w : ℝ → ℚ_[2] → ℝ} {s : Set ℝ}
    (h : IsReactionDiffusionSolution 2 1 2 4 1 1 2 (-2) u v w s) :
    IsDimensionlessSolution 2 1 2 2 (-1) 1 (fun t x => 1 / 2 * u (t / 2) x)
      (fun t x => 1 / 2 * v (t / 2) x) (fun t x => 1 / 2 * w (t / 2) x)
      ((fun t => 2 * t) '' s) := by
  have hd := (isReactionDiffusionSolution_iff 2 (by norm_num) (by norm_num)).mp h
  norm_num at hd ⊢
  exact hd

example (a : Fin (2 ^ 0) → ℝ) : vladimirovBar 2 1 (stepFunction 2 0 a) 0 = 0 := by
  have h := neg_vladimirovBar_stepFunction 2 one_pos a 0 (x := 0) (by simp)
  simpa [mulVec_apply_eq_sum, diffMatrix] using h

example : -vladimirovBar 2 1 (stepFunction 2 1 ![0, 1]) 0 = 2 / 3 := by
  rw [neg_vladimirovBar_stepFunction 2 one_pos _ 0 (by norm_num [mem_closedBall])]
  change (∑ j : Fin 2, diffMatrix 2 1 1 0 j * ![(0 : ℝ), 1] j) = _
  rw [Fin.sum_univ_two]
  norm_num [diffMatrix, couplCoeff, diffPrefactor, ballDist, padicNorm.neg, padicNorm.one,
    Real.rpow_neg]

example : ∃ a b : Traj 2 1,
    (∃ δ > 0, IsDimensionlessSolution 2 1 2 1 (-1) 1
      (fun t => stepFunction 2 1 (a.1 t)) (fun t => stepFunction 2 1 (a.2.1 t))
      (fun t => stepFunction 2 1 (a.2.2 t)) (Ioo (-δ) δ)) ∧
    (∃ δ > 0, IsDimensionlessSolution 2 1 2 1 (-1) 2
      (fun t => stepFunction 2 1 (b.1 t)) (fun t => stepFunction 2 1 (b.2.1 t))
      (fun t => stepFunction 2 1 (b.2.2 t)) (Ioo (-δ) δ)) ∧
    ∃ ε > 0, ∀ t ∈ Ioo 0 ε, a.2.2 t 1 < a.2.2 t 0 ∧ b.2.2 t 0 < b.2.2 t 1 := by
  obtain ⟨δ, hd, δ', hd', a, b, ha, hb, _, _, ε, he, _, h⟩ := exists_opposite_deposition_orderings
  exact ⟨a, b, ⟨δ, hd, (isDimensionlessSolution_stepFunction_iff 2 one_pos _ _ _ _).mpr ha.1⟩,
    ⟨δ', hd', (isDimensionlessSolution_stepFunction_iff 2 one_pos _ _ _ _).mpr hb.1⟩, ε, he, h⟩

end DomainsTest.Biology.CoralCalcificationContinuum
