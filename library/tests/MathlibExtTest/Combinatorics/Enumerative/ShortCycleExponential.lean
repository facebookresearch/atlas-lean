/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.ShortCycleExponential
import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianInvolutionExcedanceCycleSum
import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianCircularRCyclePermEGFEq

/-! # Admitting three-cycles at excedance weight two -/

open MetaMathlibExt PowerSeries

private noncomputable abbrev bounded (r : ℕ) : ℚ⟦X⟧ :=
  permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm r) 2 1

-- The two three-cycles have weights 2 and 4, totaling 3!, so the new factor is exp(u³).
private lemma admit_three : bounded 3 = bounded 2 * subst (X ^ 3) (exp ℚ) := by
  have h := boundedPermEGF_succ_eq_mul (2 : ℚ) 2
  rw [circularRCyclePermEGF_eq (2 : ℚ) 3 (by decide)] at h
  have hsum : (∑ σ : Equiv.Perm (Fin 2), (2 : ℚ) ^ excedanceCount 2 σ) = 3 := by
    exact_mod_cast (show (∑ σ : Equiv.Perm (Fin 2), (2 : ℕ) ^ excedanceCount 2 σ) = 3 by decide)
  norm_num [hsum, smul_eq_mul] at h
  rw [← map_mul] at h; norm_num [Nat.factorial] at h; exact h

-- For every degree the contribution is a convolution supported at multiples of three.
private lemma coeff_admit_three (n : ℕ) :
    coeff n (bounded 3) = ∑ i ∈ Finset.range (n + 1),
      coeff (n - i) (bounded 2) * (if 3 ∣ i then ((i / 3).factorial : ℚ)⁻¹ else 0) := by
  rw [admit_three, mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [coeff_subst_X_pow (by decide : 3 ≠ 0), coeff_exp, mul_comm]

-- In size six, one must include both one three-cycle and two three-cycles. The increase
-- in the weighted permutation count is 1200 (the EGF coefficient increases by 5/3).
example : coeff 6 (bounded 3) - coeff 6 (bounded 2) = 5 / 3 ∧
    coeff 6 (bounded 3) = 1531 / 720 := by
  have h₀ : coeff 0 (bounded 2) = 1 := by
    have ha : IsRMinusAssociatedCyclePerm 2 0 (1 : Equiv.Perm (Fin 0)) := by
      simp [IsRMinusAssociatedCyclePerm]
    rw [bounded, coeff_permExcedanceCycleEGF]; simp [Finset.filter_singleton, ha, excedanceCount]
  have h₃ : coeff 3 (bounded 2) = 7 / 6 := by
    rw [bounded, coeff_permExcedanceCycleEGF]
    have h := (involution_excedance_cycle_sum (2 : ℚ) 1 1).2
    norm_num [Finset.sum_range_succ, Nat.factorial, smul_eq_mul] at h ⊢; rw [h]; norm_num
  have h₆ : coeff 6 (bounded 2) = 331 / 720 := by
    rw [bounded, coeff_permExcedanceCycleEGF]
    have h := (involution_excedance_cycle_sum (2 : ℚ) 1 3).1
    norm_num [Finset.sum_range_succ, Nat.factorial, smul_eq_mul] at h ⊢; rw [h]; norm_num
  rw [coeff_admit_three]
  norm_num [Finset.sum_range_succ, h₃, h₀, h₆]

-- At bound zero only the empty permutation survives: `A₀ = 1`.
private lemma bounded_zero : bounded 0 = 1 := by
  ext n
  rw [bounded, coeff_permExcedanceCycleEGF, coeff_one]
  cases n with
  | zero =>
    have h : IsRMinusAssociatedCyclePerm 0 0 (1 : Equiv.Perm (Fin 0)) := by
      simp [IsRMinusAssociatedCyclePerm]
    simp [Finset.filter_singleton, h, excedanceCount]
  | succ n =>
    have hnone (σ : Equiv.Perm (Fin (n + 1))) : ¬ IsRMinusAssociatedCyclePerm 0 _ σ := by
      rintro ⟨hfix, hcyc⟩
      by_cases h1 : σ = 1
      · exact absurd (hfix 0 (by simp [h1])) (by decide)
      · obtain ⟨m, hm⟩ := Multiset.exists_mem_of_ne_zero (mt Equiv.Perm.cycleType_eq_zero.mp h1)
        have h2 := Equiv.Perm.two_le_of_mem_cycleType hm
        have h3 := hcyc m (Multiset.mem_toFinset.mpr hm)
        omega
    simp [hnone]

example : bounded 0 = 1 := bounded_zero

-- The single-cycle series at length one is `u`.
private lemma fixed_points :
    permExcedanceCycleEGF (fun n σ ↦ (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ n = 0 + 1) (2 : ℚ) 1 =
      X ^ 1 := by
  ext n
  rw [coeff_permExcedanceCycleEGF, coeff_X_pow]
  rcases n with _ | _ | n
  · simp
  · have hall (σ : Equiv.Perm (Fin 1)) : (0 < 1 ∧ ∀ i j, σ.SameCycle i j) ∧ 1 = 0 + 1 :=
      ⟨⟨by decide, fun i j ↦ by rw [Subsingleton.elim i j]⟩, rfl⟩
    rw [Finset.filter_true_of_mem (fun σ _ ↦ hall σ)]
    simp [excedanceCount, Finset.univ_unique]
  · simp

-- The `0 → 1` step: `A₁ = exp u`.
private lemma bounded_one : bounded 1 = exp ℚ := by
  have h := boundedPermEGF_succ_eq_mul (2 : ℚ) 0
  rw [fixed_points] at h
  change bounded 1 = bounded 0 * _ at h
  rw [h, bounded_zero, one_mul]
  ext n
  rw [coeff_subst_X_pow one_ne_zero]
  simp

example : bounded 1 = exp ℚ := bounded_one

-- The `1 → 2` step: the transposition has weight two, so `A₂ = exp u · exp u²` and
-- `[u²] A₂ = 1/2 + 1`.
example : coeff 2 (bounded 2) = 3 / 2 := by
  have h := boundedPermEGF_succ_eq_mul (2 : ℚ) 1
  rw [circularRCyclePermEGF_eq (2 : ℚ) (1 + 1) (by decide)] at h
  have hsum : (∑ σ : Equiv.Perm (Fin (1 + 1 - 1)), (2 : ℚ) ^ excedanceCount (1 + 1 - 1) σ) = 1 := by
    simp [excedanceCount, Finset.univ_unique]
  rw [hsum] at h
  norm_num [Nat.factorial] at h
  change bounded 2 = bounded 1 * _ at h
  rw [h, bounded_one, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [coeff_subst_X_pow (by decide : 2 ≠ 0), coeff_exp, Finset.sum_range_succ]
  norm_num
