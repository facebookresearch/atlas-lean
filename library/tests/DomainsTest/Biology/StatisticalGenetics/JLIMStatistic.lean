/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.JLIMStatistic

/-!
# Tests for the JLIM statistic

Two SNPs, the identity LD matrix for both traits and the resolution $\theta = 1/2$. The tests
check that the LD neighbourhood of each SNP is the SNP itself; that the JLIM statistic at a most
associated SNP $m^* = 0$ equals $L_1(0)/2 \cdot (w_0^2 - w_1^2)$; and that for $W = (1, 0)$, where
$w_0^2 - w_1^2 = 1$, it equals $1/(4\pi)$ at $Z = (2, 0)$ and $e^{-1/2}/(4\pi)$ at $Z = (2, 1)$.
-/

namespace DomainsTest.Biology.StatisticalGenetics.JLIMStatistic

open Domains.Biology.StatisticalGenetics.JLIMStatistic
open Domains.Biology.StatisticalGenetics.SingleCausalProfileLikelihood

private theorem ldNeighbourhood_one (i : Fin 2) :
    ldNeighbourhood (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 / 2) i = {i} := by
  ext j
  rw [mem_ldNeighbourhood, Finset.mem_singleton]
  by_cases h : i = j
  · subst h
    simp only [Matrix.one_apply_eq, one_pow, iff_true]
    norm_num
  · rw [Matrix.one_apply_ne h]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact ⟨fun h' => by norm_num at h', fun h' => absurd h'.symm h⟩

private theorem compl_nonempty (i : Fin 2) :
    (ldNeighbourhood (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 / 2) i)ᶜ.Nonempty := by
  rw [ldNeighbourhood_one]
  fin_cases i
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩

private theorem sup'_compl_one (i j : Fin 2) (hij : i ≠ j) (f : Fin 2 → ℝ) :
    (ldNeighbourhood (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 / 2) i)ᶜ.sup' (compl_nonempty i) f =
      f j := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun k hk => ?_
    rw [Finset.mem_compl, ldNeighbourhood_one, Finset.mem_singleton] at hk
    have hkj : k = j := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
    rw [hkj]
  · apply Finset.le_sup'
    rw [Finset.mem_compl, ldNeighbourhood_one, Finset.mem_singleton]
    exact Ne.symm hij

-- The closed form for two SNPs with the identity LD matrix, at a most associated SNP `m* = 0`.
private theorem jlimStatistic_one (Z W : EuclideanSpace ℝ (Fin 2)) (hZ : ∀ i, |Z i| ≤ |Z 0|) :
    jlimStatistic 1 1 (1 / 2) Z W 0 (fun i _ => compl_nonempty i) =
      profileLik 1 Z 0 / 2 * (W 0 ^ 2 - W 1 ^ 2) := by
  have h0 : (0 : Fin 2) ∈ ldNeighbourhood (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 / 2) 0 := by
    rw [ldNeighbourhood_one]
    exact Finset.mem_singleton_self 0
  rw [jlimStatistic_eq Matrix.PosDef.one Matrix.PosDef.one (fun i => Matrix.one_apply_eq i)
    (fun i => Matrix.one_apply_eq i) (1 / 2) (by norm_num) Z W 0 hZ,
    Finset.sum_eq_single_of_mem ⟨0, h0⟩ (Finset.mem_attach _ _)]
  · have h := sup'_compl_one 0 1 (by decide) fun j => W j ^ 2
    simp only [h, sub_self, zero_div, Real.exp_zero, one_mul]
  · rintro ⟨k, hk⟩ _ hne
    exfalso
    rw [ldNeighbourhood_one, Finset.mem_singleton] at hk
    exact hne (Subtype.ext hk)

-- The profile likelihood for two SNPs with the identity LD matrix.
private theorem profileLik_one (Z : EuclideanSpace ℝ (Fin 2)) (c : Fin 2) :
    profileLik 1 Z c = Real.exp ((Z c ^ 2 - (Z 0 ^ 2 + Z 1 ^ 2)) / 2) / (2 * Real.pi) := by
  have h := (causalLogLik_profile (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.PosDef.one
    (fun i => Matrix.one_apply_eq i) Z c).2.1
  simp only [inv_one, Matrix.one_mulVec, Matrix.det_one, abs_one, mul_one, dotProduct,
    Fin.sum_univ_two] at h
  rw [profileLik_def, h, Real.log_pow]
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [show 1 / 2 * (-(WithLp.ofLp Z 0 * WithLp.ofLp Z 0 + WithLp.ofLp Z 1 * WithLp.ofLp Z 1) +
      Z c ^ 2) - 1 / 2 * (((2 : ℕ) : ℝ) * Real.log (2 * Real.pi)) =
      (Z c ^ 2 - (Z 0 ^ 2 + Z 1 ^ 2)) / 2 - Real.log (2 * Real.pi) by
    push_cast; ring]
  rw [Real.exp_sub, Real.exp_log hpi]

-- `W = (1, 0)` and `Z = (2, 0)`: the statistic is `1 / (4π)`.
example :
    jlimStatistic 1 1 (1 / 2) !₂[2, 0] !₂[1, 0] 0 (fun i _ => compl_nonempty i) =
      1 / (4 * Real.pi) := by
  rw [jlimStatistic_one _ _ fun i => by fin_cases i <;> norm_num, profileLik_one]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp
  field_simp
  ring

-- `W = (1, 0)` and `Z = (2, 1)`: the same sum, `1`, but the statistic is `e^{-1/2} / (4π)`.
example : jlimStatistic 1 1 (1 / 2) !₂[2, 1] !₂[1, 0] 0 (fun i _ => compl_nonempty i) =
    Real.exp (-1 / 2) / (4 * Real.pi) := by
  rw [jlimStatistic_one _ _ fun i => by fin_cases i <;> norm_num, profileLik_one]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp
  norm_num
  field_simp
  ring

end DomainsTest.Biology.StatisticalGenetics.JLIMStatistic
