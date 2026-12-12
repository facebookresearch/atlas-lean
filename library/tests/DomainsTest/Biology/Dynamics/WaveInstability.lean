/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.WaveInstability
import Domains.Biology.Dynamics.PlanarStability
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for wave instability needing three components

Two components: the stable Jacobian `[[-1, -1], [1, -1]]`, which has damped oscillatory modes,
with diffusion rates `1` and `2` and squared wavenumber `1` has neither a wave neutral mode nor
a wave instability. Three components: the stable Jacobian `[[1, 0, 1], [0, 2, 1], [8, -27, -6]]`,
whose characteristic polynomial is `(z + 1)³` and whose leading `2 × 2` principal submatrix has
trace `3` and determinant `2`, gets a wave neutral mode from diffusion in the third component
alone. The least number of components with a wave neutral mode is `3`, so two components admit
none.

Source: E. Villar-Sepúlveda and A. R. Champneys, *General conditions for Turing and wave
instabilities in reaction–diffusion systems*, J. Math. Biol. 86 (2023), 39, Section 3, Lemma 8
and Proposition 1, doi:10.1007/s00285-023-01870-3.
-/

@[expose] public section

namespace DomainsTest.Biology.Dynamics.WaveInstability

open Matrix
open WantedExt.Biology.WaveInstabilityWanted (HasImaginaryPair HasUnstableNonrealPair)
open Domains.Biology.Dynamics.WaveInstability

private def J₂ : Matrix (Fin 2) (Fin 2) ℝ := !![-1, -1; 1, -1]

private theorem stable₂ : J₂.IsHurwitz := by
  rw [MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos]
  norm_num [J₂, trace_fin_two, det_fin_two]

/-- Two components: no wave neutral mode and no wave instability. -/
example :
    ¬ HasImaginaryPair (J₂ - (1 : ℝ) • diagonal ![1, 2]) ∧
      ¬ HasUnstableNonrealPair (J₂ - (1 : ℝ) • diagonal ![1, 2]) := by
  obtain ⟨h₁, h₂, -⟩ := waveNeutralMode_needs_three_components.1 J₂ stable₂ ![1, 2]
    (fun i => by fin_cases i <;> norm_num) 1 one_pos
  exact ⟨h₁, h₂⟩

private def J₃ : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 1; 0, 2, 1; 8, -27, -6]

private theorem charpoly_J₃ : J₃.charpoly = (Polynomial.X + 1) ^ 3 := by
  rw [Matrix.charpoly, det_fin_three]
  simp [J₃, map_ofNat]
  ring

private theorem stable₃ : J₃.IsHurwitz := by
  intro z hz
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, charpoly_J₃] at hz
  have hz' : (z + 1) ^ 3 = 0 := by simpa [Polynomial.IsRoot] using hz
  have h₁ : z + 1 = 0 := (pow_eq_zero_iff (by norm_num)).1 hz'
  have : z = -1 := by linear_combination h₁
  rw [this]
  norm_num

/-- Three components: diffusion in the third component alone gives a wave neutral mode. -/
example :
    ∃ d : Fin 3 → ℝ, d 0 = 0 ∧ d 1 = 0 ∧ 0 < d 2 ∧
      ∃ μ : ℝ, 0 < μ ∧ HasImaginaryPair (J₃ - μ • diagonal d) := by
  obtain ⟨d, -, h₀, h₁, h₂, μ, hμ, h⟩ := waveNeutralMode_needs_three_components.2.1 J₃ stable₃ 0 1
    (by decide) (by norm_num [J₃]) (by rw [det_fin_two]; norm_num [J₃])
  exact ⟨d, h₀, h₁, h₂ 2 (by decide) (by decide), μ, hμ, h⟩

/-- Two components never give a wave neutral mode around a stable equilibrium. -/
example :
    ¬ ∃ J : Matrix (Fin 2) (Fin 2) ℝ, J.IsHurwitz ∧
      ∃ d : Fin 2 → ℝ, (∀ i, 0 ≤ d i) ∧ ∃ μ : ℝ, 0 < μ ∧
        HasImaginaryPair (J - μ • diagonal d) := fun h =>
  absurd (waveNeutralMode_needs_three_components.2.2.2 h) (by norm_num)

end DomainsTest.Biology.Dynamics.WaveInstability
