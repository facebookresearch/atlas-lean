/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.DiscreteProlateSpheroidalSequences

/-! # Tests for Slepian discrete prolate spheroidal sequences -/

namespace MathlibExtTest.Analysis.Fourier.DiscreteProlateSpheroidalSequences

open MathlibExt.Analysis.Fourier.DiscreteProlateSpheroidalSequences
open scoped Real Matrix

-- The diagonal entries are `2W`, and the entry next to the diagonal for `W = 1/4` is
-- `sin(-π/2) / (-π) = 1/π`.
example : spectralConcentrationMatrix 2 (1 / 4) 0 0 = 1 / 2 := by
  rw [spectralConcentrationMatrix_apply]
  norm_num

example : spectralConcentrationMatrix 2 (1 / 4) 0 1 = 1 / π := by
  rw [spectralConcentrationMatrix_apply]
  simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte]
  have h : 2 * π * (1 / 4) * (((0 : Fin 2) : ℕ) - ((1 : Fin 2) : ℕ) : ℝ) = -(π / 2) := by
    simp
    ring
  have h' : π * (((0 : Fin 2) : ℕ) - ((1 : Fin 2) : ℕ) : ℝ) = -π := by simp
  rw [h, h', Real.sin_neg, Real.sin_pi_div_two, neg_div_neg_eq]

-- The matrix is symmetric, and it has an orthonormal eigenbasis with non-increasing
-- eigenvalues.
example (N : ℕ) (W : ℝ) : (spectralConcentrationMatrix N W).IsHermitian :=
  isHermitian_spectralConcentrationMatrix N W

example (N : ℕ) (W : ℝ) : ∃ (v : Fin N → EuclideanSpace ℝ (Fin N)) (μ : Fin N → ℝ),
    Orthonormal ℝ v ∧ (∀ k, spectralConcentrationMatrix N W *ᵥ ⇑(v k) = μ k • ⇑(v k)) ∧
      Antitone μ :=
  exists_orthonormal_eigenbasis N W

-- For one sample, the unit vector with eigenvalue `2W` is the family of sequences.
private noncomputable def unitTaper : Fin 1 → EuclideanSpace ℝ (Fin 1) :=
  fun i => EuclideanSpace.basisFun (Fin 1) ℝ i

private theorem unitTaper_apply (k n : Fin 1) : unitTaper k n = 1 := by
  rw [unitTaper, EuclideanSpace.basisFun_apply, Subsingleton.elim k n]
  simp

example (W : ℝ) : IsDPSSFamily 1 W unitTaper (fun _ => 2 * W) := by
  rw [isDPSSFamily_iff]
  refine ⟨(EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal, fun k => ?_,
    fun _ _ _ => le_rfl, fun k _ => ?_, fun k hk => ?_⟩
  · funext m
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul,
      unitTaper_apply, spectralConcentrationMatrix_apply, Subsingleton.elim m 0, ↓reduceIte]
  · rw [Fin.sum_univ_one, unitTaper_apply]
    exact one_pos
  · exact absurd hk (by rw [Subsingleton.elim k 0]; decide)

-- Its wave function is constantly `1`.
example (f : ℝ) : dpswf unitTaper 0 f = 1 := by
  rw [dpswf_apply, Fin.sum_univ_one, unitTaper_apply]
  simp

-- The squared modulus of its wave function equals that of the plain discrete-time Fourier
-- transform of the sequence extended by zero.
example (f : ℝ) :
    ‖dpswf unitTaper 0 f‖ ^ 2 =
      ‖MathlibExt.Analysis.Fourier.DiscreteTimeFourier.dtft
        (∑ n : Fin 1, lp.single 1 (n : ℤ) ((unitTaper 0 n : ℝ) : ℂ))
        (f : UnitAddCircle)‖ ^ 2 :=
  norm_dpswf_sq unitTaper 0 f

end MathlibExtTest.Analysis.Fourier.DiscreteProlateSpheroidalSequences
