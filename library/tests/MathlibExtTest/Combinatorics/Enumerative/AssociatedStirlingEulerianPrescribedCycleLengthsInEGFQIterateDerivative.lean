/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianPrescribedCycleLengthsInEGFQIterateDerivative

open MetaMathlibExt PowerSeries

-- With no marked points, introducing the cycle weight amounts to scaling the logarithm.
example (L : PowerSeries ℚ) (h0 : constantCoeff L = 0)
    (hL : subst L (PowerSeries.exp ℚ) =
      permExcedanceCycleEGF
        (fun n σ => ∀ i : Fin n, (Finset.univ.filter (σ.SameCycle i)).card ∈
          ({2} : Finset ℕ)) 3 1) :
    permExcedanceCycleEGF
        (fun n σ => ∀ i : Fin n, (Finset.univ.filter (σ.SameCycle i)).card ∈
          ({2} : Finset ℕ)) 3 2 =
      subst (C 2 * L) (PowerSeries.exp ℚ) := by
  have h := prescribedCycleLengthsInEGF_q_iterate_derivative (R := ℚ) 3 2 0 (fun _ => 2)
    (by simp) {2} (by simp) L h0 hL
  simp only [Function.iterate_zero, id_eq, pow_zero, one_mul, map_one, Finset.range_zero,
    Finset.prod_empty] at h
  rw [← h]
  ext n
  rw [coeff_permExcedanceCycleEGF, coeff_permExcedanceCycleEGF]
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext σ
  simp [FirstPointsInDistinctCycles]

private theorem transposition_log :
    subst ((X : PowerSeries ℚ) ^ 2) (PowerSeries.exp ℚ) =
      permExcedanceCycleEGF
        (fun n σ => ∀ i : Fin n, (Finset.univ.filter (σ.SameCycle i)).card ∈
          ({2} : Finset ℕ)) (2 : ℚ) 1 := by
  have hC : (2 : ℚ)⁻¹ • (1 * 2 : ℚ) = 1 := by norm_num [smul_eq_mul]
  rw [← show permExcedanceCycleEGF (IsRCyclePerm 2) (2 : ℚ) 1 =
      subst (X ^ 2) (PowerSeries.exp ℚ) by
    rw [fixedPointFreeInvolutionEGF_q_eq_exp, hC, map_one, one_mul]]
  ext n
  rw [coeff_permExcedanceCycleEGF, coeff_permExcedanceCycleEGF]
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext σ
  simp [IsRCyclePerm]

private theorem eulerian_one :
    (∑ σ : Equiv.Perm (Fin 1), (2 : ℚ) ^ excedanceCount 1 σ) = 1 := by
  have hzero : ∀ σ : Equiv.Perm (Fin 1), excedanceCount 1 σ = 0 := by decide
  simp [hzero]

private theorem eulerian_two :
    (∑ σ : Equiv.Perm (Fin 2), (2 : ℚ) ^ excedanceCount 2 σ) = 3 := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
      {1, Equiv.swap (0 : Fin 2) 1} := by decide
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap (0 : Fin 2) 1 := by decide
  have hid : excedanceCount 2 (1 : Equiv.Perm (Fin 2)) = 0 := by decide
  have hswap : excedanceCount 2 (Equiv.swap (0 : Fin 2) 1) = 1 := by decide
  rw [huniv, Finset.sum_insert (by simpa only [Finset.mem_singleton] using hne),
    Finset.sum_singleton, hid, hswap]
  norm_num

/-- The Eulerian weight with the free labels normalized by their factorial. -/
private noncomputable def eulerianFactor (m : ℕ) : PowerSeries ℚ :=
  C (((m.factorial : ℚ)⁻¹) • ∑ σ : Equiv.Perm (Fin m), (2 : ℚ) ^ excedanceCount m σ) *
    X ^ m

private theorem eulerianFactor_one : eulerianFactor 1 = X := by
  rw [eulerianFactor, eulerian_one]
  simp

private theorem eulerianFactor_two : eulerianFactor 2 = C (3 / 2) * X ^ 2 := by
  have h : ((((2 : ℕ).factorial : ℚ)⁻¹) • (3 : ℚ)) = 3 / 2 := by
    norm_num [Nat.factorial, smul_eq_mul]
  rw [eulerianFactor, eulerian_two, h]

-- The marked 2-cycle and 3-cycle leave a series of unmarked transpositions.
example :
    (PowerSeries.derivative (R := ℚ))^[2]
      (permExcedanceCycleEGF
        (fun n σ => (FirstPointsInDistinctCycles 2 n σ ∧ ∀ i : Fin n, (i : ℕ) < 2 →
          (Finset.univ.filter (σ.SameCycle i)).card = if (i : ℕ) = 0 then 2 else 3) ∧
          ∀ i : Fin n, (∀ j : Fin n, (j : ℕ) < 2 → ¬ σ.SameCycle i j) →
            (Finset.univ.filter (σ.SameCycle i)).card ∈ ({2} : Finset ℕ)) 2 3) =
      C 54 * X ^ 3 * subst (C 3 * X ^ 2) (PowerSeries.exp ℚ) := by
  have hr : ∀ i < 2, 2 ≤ (if i = (0 : ℕ) then 2 else 3) := by
    intro i _
    split <;> decide
  have h := prescribedCycleLengthsInEGF_q_iterate_derivative (R := ℚ) 2 3 2
    (fun i => if i = 0 then 2 else 3) hr {2} (by simp) (X ^ 2) (by simp)
    transposition_log
  rw [h]
  change C (3 ^ 2 * 2 ^ 2 : ℚ) *
    (∏ i ∈ Finset.range 2, eulerianFactor ((if i = 0 then 2 else 3) - 1)) * _ = _
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  change C (3 ^ 2 * 2 ^ 2 : ℚ) * (eulerianFactor 1 * eulerianFactor 2) * _ = _
  rw [eulerianFactor_one, eulerianFactor_two, show (3 ^ 2 * 2 ^ 2 : ℚ) = 36 by norm_num]
  rw [show (X : PowerSeries ℚ) ^ 3 = X * X ^ 2 by ring]
  rw [show (54 : ℚ) = 36 * (3 / 2) by norm_num, map_mul]
  ac_rfl

-- Two marked 2-cycles are required even when their prescribed lengths agree.
example :
    coeff 2 ((PowerSeries.derivative (R := ℚ))^[2]
      (permExcedanceCycleEGF
        (fun n σ => (FirstPointsInDistinctCycles 2 n σ ∧ ∀ i : Fin n, (i : ℕ) < 2 →
          (Finset.univ.filter (σ.SameCycle i)).card = 2) ∧
          ∀ i : Fin n, (∀ j : Fin n, (j : ℕ) < 2 → ¬ σ.SameCycle i j) →
            (Finset.univ.filter (σ.SameCycle i)).card ∈ ({2} : Finset ℕ)) 2 3)) = 36 := by
  rw [prescribedCycleLengthsInEGF_q_iterate_derivative (R := ℚ) 2 3 2
    (fun _ => 2) (by simp) {2} (by simp) (X ^ 2) (by simp) transposition_log]
  change coeff 2 (C (3 ^ 2 * 2 ^ 2 : ℚ) *
    (∏ _ ∈ Finset.range 2, eulerianFactor 1) * _) = 36
  have h₀ : constantCoeff (C (3 : ℚ) * X ^ 2) = 0 := by simp
  have hconst : constantCoeff (subst (C (3 : ℚ) * X ^ 2) (PowerSeries.exp ℚ)) = 1 :=
    (PowerSeries.constantCoeff_subst_of_constantCoeff_zero h₀ (PowerSeries.exp ℚ)).trans (by simp)
  rw [Finset.prod_const, Finset.card_range, eulerianFactor_one, mul_assoc, coeff_C_mul,
    coeff_X_pow_mul', ite_eq_left (by decide : 2 ≤ 2), Nat.sub_self, coeff_zero_eq_constantCoeff,
    hconst]
  norm_num
