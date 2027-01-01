/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.SpectralFeatureBonus
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

/-!
# Tests for the bonus of spectral features

* `bonus_identity`: when every state stays where it is, the bonus with all features is `1 / d(s)²`,
  for every eigenbasis.
* The chain `nearly` on three states has two similar rows, those of the states `0` and `1`; it is
  stochastic and invertible (`isUnit_nearly`). The weights `(P Pᵀ)⁻¹_{ss}` are `2`, `4` and `1`
  (`gram_inv_nearly`). With the frequencies `freq = (3/10, 2/5, 3/10)`, the state `1` is visited
  more often than the state `2`, yet its bonus is larger: `25` against `100 / 9`
  (`more_visits_larger_bonus`, for an eigenbasis given by the spectral theorem).
-/

open Finset Matrix Cslib.Algorithms.Lean.MarkovDecision.SpectralFeatureBonus

namespace CSLibExtTest.Algorithms.Lean.MDP.SpectralFeatureBonus

/-! ### States that stay where they are -/

theorem bonus_identity {S ι : Type*} [Fintype S] [DecidableEq S] [Fintype ι] {d : S → ℝ}
    (hd : ∀ s, d s ≠ 0) (u : OrthonormalBasis ι ℝ (EuclideanSpace ℝ S)) (c : ι → ℝ)
    (hu : ∀ i, (diagonal d * (1 : Matrix S S ℝ) * (diagonal d * 1)ᵀ) *ᵥ ⇑(u i) = c i • ⇑(u i))
    (s : S) : bonus u c univ s = 1 / d s ^ 2 := by
  rw [((spectral_feature_bonus isUnit_one hd u c hu s).1).2]
  simp

/-! ### A state visited more often with a larger bonus -/

-- A chain on three states: the row of the state `1` is close to that of the state `0`.
noncomputable def nearly : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 1 / 2, 1 / 2, 0; 0, 0, 1]

-- The frequencies of the states.
noncomputable def freq : Fin 3 → ℝ := ![3 / 10, 2 / 5, 3 / 10]

theorem nearly_mem : nearly ∈ rowStochastic ℝ (Fin 3) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [nearly]
  · fin_cases i <;> norm_num [nearly, Fin.sum_univ_three]

theorem isUnit_nearly : IsUnit nearly := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_fin_three]
  simp [nearly]

theorem gram_nearly : nearly * nearlyᵀ = !![1, 1 / 2, 0; 1 / 2, 1 / 2, 0; 0, 0, 1] := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [transpose_apply]
  fin_cases i <;> fin_cases j <;> norm_num [nearly, Fin.sum_univ_three]

theorem gram_inv_nearly :
    (nearly * nearlyᵀ)⁻¹ = !![2, -2, 0; -2, 4, 0; 0, 0, 1] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [gram_nearly]
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three] <;> norm_num

theorem freq_ne_zero : ∀ s, freq s ≠ 0 := by
  intro s
  fin_cases s <;> simp [freq]

-- The matrix `A Aᵀ` is symmetric.
theorem isHermitian_aat :
    (diagonal freq * nearly * (diagonal freq * nearly)ᵀ).IsHermitian := by
  have h := isHermitian_mul_conjTranspose_self (diagonal freq * nearly)
  rwa [conjTranspose_eq_transpose_of_trivial] at h

theorem more_visits_larger_bonus :
    freq 2 < freq 1 ∧
      bonus isHermitian_aat.eigenvectorBasis isHermitian_aat.eigenvalues univ 2 <
        bonus isHermitian_aat.eigenvectorBasis isHermitian_aat.eigenvalues univ 1 ∧
      bonus isHermitian_aat.eigenvectorBasis isHermitian_aat.eigenvalues univ 1 = 25 ∧
      bonus isHermitian_aat.eigenvectorBasis isHermitian_aat.eigenvalues univ 2 = 100 / 9 := by
  have hb : ∀ s, bonus isHermitian_aat.eigenvectorBasis isHermitian_aat.eigenvalues univ s =
      (nearly * nearlyᵀ)⁻¹ s s / freq s ^ 2 := fun s =>
    ((spectral_feature_bonus isUnit_nearly freq_ne_zero _ _
      isHermitian_aat.mulVec_eigenvectorBasis s).1).2
  have h1 : bonus isHermitian_aat.eigenvectorBasis isHermitian_aat.eigenvalues univ 1 = 25 := by
    rw [hb, gram_inv_nearly]
    simp [freq]
    norm_num
  have h2 : bonus isHermitian_aat.eigenvectorBasis isHermitian_aat.eigenvalues univ 2 =
      100 / 9 := by
    rw [hb, gram_inv_nearly]
    simp [freq]
    norm_num
  refine ⟨by simp [freq]; norm_num, by rw [h1, h2]; norm_num, h1, h2⟩

end CSLibExtTest.Algorithms.Lean.MDP.SpectralFeatureBonus
