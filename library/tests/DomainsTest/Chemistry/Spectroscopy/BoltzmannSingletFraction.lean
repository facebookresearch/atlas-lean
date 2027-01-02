/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.Spectroscopy.BoltzmannSingletFraction

/-!
# Checks of the singlet population and gap inversion

Zero gap gives the formal value `1 / 4`. At positive Boltzmann constant and temperature, this is
the population of one of four equally weighted sublevels. Gaps of `k_B T log 2` and `−k_B T log 3`
then give fractions `1 / 7` and `1 / 2`. The final checks recover an arbitrary gap and an arbitrary
fraction in `(0, 1)` by going around the inverse in each direction.
-/

@[expose] public section

namespace Domains.Chemistry.Spectroscopy.BoltzmannSingletFraction

private theorem zero_gap_check (k_B T : ℝ) : singletFraction 0 k_B T = 1 / 4 := by
  norm_num [singletFraction]

private theorem positive_gap_check {k_B T : ℝ} (hk : 0 < k_B) (hT : 0 < T) :
    singletFraction (k_B * T * Real.log 2) k_B T = 1 / 7 := by
  rw [singletFraction, mul_div_cancel_left₀ _ (mul_pos hk hT).ne', Real.exp_log (by norm_num)]
  norm_num

private theorem canonical_shifted_energies_check (E : ℝ) :
    Chemistry.FiniteEnsembles.boltzmannProb (![E + Real.log 2, E, E, E] : Fin 4 → ℝ) 1 0 =
      1 / 7 := by
  simpa using boltzmannProb_singlet (E + Real.log 2) E 1 1 (by norm_num) |>.trans
    (by simpa using positive_gap_check (k_B := 1) (T := 1) zero_lt_one zero_lt_one)

-- A fifth level contributes to the partition function, but not to the conditional fraction.
open Chemistry.FiniteEnsembles in
private theorem conditioning_check (E_S E_T E_other : ℝ) :
    let E := ![E_S, E_T, E_T, E_T, E_other]
    let n := fun i : Fin 4 => boltzmannProb E 1 i.castSucc
    n 0 / (∑ i, n i) = singletFraction (E_S - E_T) 1 1 := by
  intro E n
  refine ((equilibrium_singletFraction zero_lt_one zero_lt_one).1 E_S E_T n ?_).2
  refine ⟨(partitionFunction E 1)⁻¹, inv_pos.mpr (partitionFunction_pos E 1), fun i => ?_⟩
  have hE : E i.castSucc = ![E_S, E_T, E_T, E_T] i := by fin_cases i <;> rfl
  simp only [n, boltzmannProb, hE, one_mul, div_one]
  exact div_eq_inv_mul _ _

private theorem inverted_gap_check {k_B T : ℝ} (hk : 0 < k_B) (hT : 0 < T) :
    singletFraction (-(k_B * T * Real.log 3)) k_B T = 1 / 2 := by
  rw [singletFraction, neg_div, mul_div_cancel_left₀ _ (mul_pos hk hT).ne', Real.exp_neg,
    Real.exp_log (by norm_num)]
  norm_num

private theorem recover_gap_check (ΔE : ℝ) {k_B T : ℝ} (hk : 0 < k_B) (hT : 0 < T) :
    let f := singletFraction ΔE k_B T
    k_B * T * Real.log ((1 - f) / (3 * f)) = ΔE :=
  ((singletFraction_eq_iff_gap_eq hk hT (singletFraction_mem_Ioo ΔE k_B T)).mp rfl).symm

private theorem recover_fraction_check {f k_B T : ℝ} (hf : f ∈ Set.Ioo 0 1)
    (hk : 0 < k_B) (hT : 0 < T) :
    singletFraction (k_B * T * Real.log ((1 - f) / (3 * f))) k_B T = f :=
  (singletFraction_eq_iff_gap_eq hk hT hf).mpr rfl

end Domains.Chemistry.Spectroscopy.BoltzmannSingletFraction
