/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.EdgeCovarianceDecomposition
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests of the edge decomposition: the two-state channel

A population of `N = 3` channels switches between a closed state `0` and an open state `1`: edge
`0` opens at rate `1` and edge `1` closes at rate `2`. The tests check: the transposed generator
is `!![-1, 2; 1, -2]`, with `π = (2/3, 1/3)` in its kernel and a one-dimensional kernel; for each
edge `k`, `B_k B_kᵀ = 2 E` with `E = !![1, -1; -1, 1]`; `C = 3 (diag π - π πᵀ)` equals `(2/3) E`;
for each edge, every solution in `𝒴` of `L C_k + C_k Lᵀ = -B_k B_kᵀ` equals `(1/3) E`; for the
open-state indicator `M = (0, 1)`, `Mᵀ ((1/3) E) M = 1/3`, the two edges' values add up to
`Mᵀ C M`, and `Mᵀ C M = 2/3`; and `∫₀^∞ (e^{tL} B₀ B₀ᵀ (e^{tL})ᵀ)₁₁ dt = 1/3` for the opening
edge `0`.
-/

open Finset Matrix ProbabilityTheory Domains.Biology.Neuroscience.EdgeCovarianceDecomposition

namespace DomainsTest.Biology.Neuroscience.EdgeCovarianceDecomposition

/-- Source states of the two edges: edge `0` leaves the closed state, edge `1` the open one. -/
local notation "chanSrc" => (![0, 1] : Fin 2 → Fin 2)

/-- Target states of the two edges. -/
local notation "chanTgt" => (![1, 0] : Fin 2 → Fin 2)

/-- Opening rate `1` and closing rate `2`. -/
local notation "chanRate" => (![1, 2] : Fin 2 → ℝ)

/-- The stationary distribution of the two-state channel. -/
local notation "chanPi" => (![2 / 3, 1 / 3] : Fin 2 → ℝ)

/-- The symmetric matrix with zero column sums on two states. -/
local notation "chanE" => (!![1, -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ)

private theorem chan_generator :
    transposedGenerator chanSrc chanTgt chanRate = !![-1, 2; 1, -2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transposedGenerator, stoichiometry, Matrix.sum_apply,
      Fin.sum_univ_two, vecMulVec_apply, Pi.single_apply]

private theorem chan_stationary : transposedGenerator chanSrc chanTgt chanRate *ᵥ chanPi = 0 := by
  rw [chan_generator]
  ext i; fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]

private theorem chan_finrank_ker :
    Module.finrank ℝ (LinearMap.ker (transposedGenerator chanSrc chanTgt chanRate).mulVecLin)
      = 1 := by
  have hv : (⟨chanPi, chan_stationary⟩ :
      LinearMap.ker (transposedGenerator chanSrc chanTgt chanRate).mulVecLin) ≠ 0 :=
    fun h => by simpa [] using congrFun (congrArg Subtype.val h) 1
  refine (finrank_eq_one_iff_of_ne_zero' _ hv).2 fun w => ⟨3 * w.1 1, Subtype.ext ?_⟩
  have h0 : (!![-1, 2; 1, -2] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w.1 = 0 := by
    rw [← chan_generator]; exact w.2
  have hw : w.1 0 = 2 * w.1 1 := by
    have := congrFun h0 0
    simp [mulVec, dotProduct, Fin.sum_univ_two] at this
    linarith
  ext i; fin_cases i <;> simp [hw] <;> ring

private theorem chan_noise_apply (k i l : Fin 2) :
    noiseMatrix chanSrc chanTgt chanRate 3 chanPi k i l =
      if l = k then √2 * stoichiometry chanSrc chanTgt k i else 0 := by
  have hJ : ((3 : ℕ) : ℝ) * chanRate k * chanPi (chanSrc k) = 2 := by
    fin_cases k <;> norm_num
  simp only [noiseMatrix, of_apply, hJ]

private theorem chan_noise (k : Fin 2) :
    noiseMatrix chanSrc chanTgt chanRate 3 chanPi k *
      (noiseMatrix chanSrc chanTgt chanRate 3 chanPi k)ᵀ = (2 : ℝ) • chanE := by
  have h2 : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, chan_noise_apply, Fin.sum_univ_two]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [stoichiometry, h2]

private theorem chan_covariance : stationaryCovariance 3 chanPi = (2 / 3 : ℝ) • chanE := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [stationaryCovariance, diagonal_apply, vecMulVec_apply]

/-- For each edge `k` of the two-state channel, `(1/3) E` lies in `𝒴` and solves
`L C_k + C_k Lᵀ = -B_k B_kᵀ`. -/
private theorem chan_solution (k : Fin 2) : (1 / 3 : ℝ) • chanE ∈ symmZeroColSum (Fin 2) ∧
    transposedGenerator chanSrc chanTgt chanRate * ((1 / 3 : ℝ) • chanE) +
        ((1 / 3 : ℝ) • chanE) * (transposedGenerator chanSrc chanTgt chanRate)ᵀ =
      -(noiseMatrix chanSrc chanTgt chanRate 3 chanPi k *
        (noiseMatrix chanSrc chanTgt chanRate 3 chanPi k)ᵀ) := by
  have hE : chanE ∈ symmZeroColSum (Fin 2) := by
    refine mem_symmZeroColSum.2 ⟨?_, fun j => ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · fin_cases j <;> simp [Fin.sum_univ_two]
  refine ⟨Submodule.smul_mem _ _ hE, ?_⟩
  have hT : (!![-1, 2; 1, -2] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = !![-1, 1; 2, -2] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [chan_noise, chan_generator, hT]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- For the two-state channel: for each edge `k`, every `C_k ∈ 𝒴` with
`L C_k + C_k Lᵀ = -B_k B_kᵀ` equals `(1/3) E`; for the open-state indicator `M`, the two values
`Mᵀ ((1/3) E) M` add up to `Mᵀ C M`, and each is `1/3`. -/
example :
    (∀ k, ∀ Ck, Ck ∈ symmZeroColSum (Fin 2) ∧
      transposedGenerator chanSrc chanTgt chanRate * Ck +
          Ck * (transposedGenerator chanSrc chanTgt chanRate)ᵀ =
        -(noiseMatrix chanSrc chanTgt chanRate 3 chanPi k *
          (noiseMatrix chanSrc chanTgt chanRate 3 chanPi k)ᵀ) → Ck = (1 / 3 : ℝ) • chanE) ∧
    ∑ _k : Fin 2, ![0, 1] ⬝ᵥ (((1 / 3 : ℝ) • chanE) *ᵥ ![0, 1]) =
      ![0, 1] ⬝ᵥ (stationaryCovariance 3 chanPi *ᵥ ![0, 1]) ∧
    ![0, 1] ⬝ᵥ (((1 / 3 : ℝ) • chanE) *ᵥ ![0, 1]) = 1 / 3 := by
  have hthm := stationaryCovariance_edge_decomposition chanSrc chanTgt
    (α := chanRate) (fun k => by fin_cases k <;> norm_num) 3
    (π := chanPi) (fun i => by fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two]) chan_stationary chan_finrank_ker
  simp only at hthm
  obtain ⟨-, hex, hdec⟩ := hthm
  refine ⟨fun k Ck hCk => (hex k).unique hCk (chan_solution k), ?_, ?_⟩
  · exact (hdec (fun _ => (1 / 3 : ℝ) • chanE) chan_solution).2 ![0, 1]
  · norm_num [mulVec, dotProduct, Fin.sum_univ_two]

/-- For the opening edge `0` of the two-state channel,
`∫₀^∞ (e^{tL} B₀ B₀ᵀ (e^{tL})ᵀ)₁₁ dt = 1/3`. -/
example : ∫ t in Set.Ioi (0 : ℝ),
    (NormedSpace.exp (t • transposedGenerator chanSrc chanTgt chanRate) *
      (noiseMatrix chanSrc chanTgt chanRate 3 chanPi 0 *
        (noiseMatrix chanSrc chanTgt chanRate 3 chanPi 0)ᵀ) *
      (NormedSpace.exp (t • transposedGenerator chanSrc chanTgt chanRate))ᵀ) 1 1 = 1 / 3 := by
  have hdb : IsDetailedBalance chanPi (transposedGenerator chanSrc chanTgt chanRate)ᵀ := by
    rw [chan_generator]
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [transpose_apply]
  have h := (edge_contribution_eq_integral chanSrc chanTgt (α := chanRate)
    (fun k => by fin_cases k <;> norm_num) 3 (π := chanPi) (fun i => by fin_cases i <;> norm_num)
    hdb chan_finrank_ker 0 (chan_solution 0).1 (chan_solution 0).2 1 1).2
  rw [← h]
  norm_num

/-- For the open-state indicator `M` of the two-state channel, `Mᵀ C M = 2/3`. -/
example : ![0, 1] ⬝ᵥ (stationaryCovariance 3 chanPi *ᵥ ![0, 1]) = 2 / 3 := by
  rw [chan_covariance]
  norm_num [mulVec, dotProduct, Fin.sum_univ_two]

end DomainsTest.Biology.Neuroscience.EdgeCovarianceDecomposition
