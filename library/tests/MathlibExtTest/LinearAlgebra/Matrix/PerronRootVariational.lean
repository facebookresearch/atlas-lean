/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.Matrix.PerronRootVariational
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the Donsker–Varadhan formula for the Perron root

The examples read the indices as the habitat patches of a source–sink metapopulation, $D$ as its
dispersal matrix and $m$ as its mean offspring numbers, as Bansaye and Lambert do.

Two patches with fully mixing dispersal, each offspring landing in either patch with probability
`1/2`, and mean offspring numbers `1` and `4` have growth rate `5/2`, the spectral radius of the
mean matrix, and the maximizer of `R - I` differs from the stationary distribution `(1/2, 1/2)` of
the random disperser; with equal means `3` and `3` the maximizer is that stationary distribution.

Three patches with dispersal `1 → 2`, `2 → 3` and `3 → 1` or `3 → 2` with probability `1/2` each
form an irreducible and aperiodic chain with stationary distribution `(1/5, 2/5, 2/5)`. With mean
offspring numbers `(1, 2, 1/2)`, which are not all equal, the mean matrix has the positive
eigenvector `(1, 1, 1/2)` for the eigenvalue `1`, and the stationary distribution is the maximizer
of `R - I`. This contradicts the "only if" direction of the last claim of Theorem 4.1 of the
source.

Source: V. Bansaye and A. Lambert, "New approaches of source-sink metapopulations decoupling the
roles of demography and dispersal", arXiv:1210.4641v1 (2012), Section 4.1, equation (2) and
Theorem 4.1.
-/

namespace MathlibExtTest.LinearAlgebra.Matrix.PerronRootVariational

open _root_.Matrix _root_.Matrix.DonskerVaradhan

/-! ### Two fully mixing patches -/

/-- Fully mixing dispersal between two patches. -/
private noncomputable def D2 : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]

private theorem D2_isIrreducible : D2.IsIrreducible :=
  Matrix.IsPrimitive.isIrreducible ⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num [D2],
    1, one_pos, fun i j => by fin_cases i <;> fin_cases j <;> norm_num [D2]⟩

private theorem D2_stochastic : ∀ i, ∑ j, D2 i j = 1 := fun i => by
  fin_cases i <;> norm_num [D2, Fin.sum_univ_two]

private theorem D2_stationary : ![1 / 2, 1 / 2] ᵥ* D2 = ![1 / 2, 1 / 2] := by
  ext j
  fin_cases j <;> norm_num [D2, vecMul, dotProduct, Fin.sum_univ_two]

/-- The mean matrix for means `1` and `4` has the eigenvector `(1, 4)` for the eigenvalue `5/2`. -/
private theorem mean14_eigen :
    (diagonal ![1, 4] * D2) *ᵥ ![1, 4] = (5 / 2 : ℝ) • ![1, 4] := by
  ext i
  fin_cases i <;> norm_num [D2, mulVec, dotProduct, diagonal_mul, Fin.sum_univ_two]

/-- With means `1` and `4` the growth rate `5/2` is the spectral radius of the mean matrix and the
maximum of `R - I`. -/
example : spectralRadius ℂ ((diagonal ![1, 4] * D2).map (algebraMap ℝ ℂ)) =
      ENNReal.ofReal (5 / 2) ∧
    IsGreatest ((fun f => ((∑ i, f i * Real.log (![1, 4] i) : ℝ) : EReal) - rateFunction D2 f) ''
      {f : Fin 2 → ℝ | (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1}) (Real.log (5 / 2)) :=
  isGreatest_reward_sub_rateFunction D2_isIrreducible (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num) mean14_eigen

/-- With means `1` and `4` the maximizer is not the stationary distribution `(1/2, 1/2)`:
`(log 1 + log 4) / 2 = log 2 < log (5/2)`. -/
example : ∃! φ : Fin 2 → ℝ, (∀ i, 0 ≤ φ i) ∧ ∑ i, φ i = 1 ∧
      ((∑ i, φ i * Real.log (![1, 4] i) : ℝ) : EReal) - rateFunction D2 φ = Real.log (5 / 2) ∧
      φ ≠ ![1 / 2, 1 / 2] := by
  have hm : ∀ i, 0 < (![1, 4] : Fin 2 → ℝ) i := fun i => by fin_cases i <;> norm_num
  have hx : ∀ i, 0 < (![1, 4] : Fin 2 → ℝ) i := hm
  obtain ⟨φ, ⟨hφ0, hφ1, hφ⟩, huniq⟩ :=
    existsUnique_reward_sub_rateFunction_eq D2_isIrreducible hm hx mean14_eigen
  have hne : φ ≠ ![1 / 2, 1 / 2] := by
    intro h
    have := ((eq_stationary_iff D2_isIrreducible D2_stochastic hm hx mean14_eigen
      (fun i => by fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_two]) D2_stationary
      hφ0 hφ1 hφ).2.1).1 h
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.log_one,
      mul_zero, zero_add, h4] at this
    have hlt : Real.log 2 < Real.log (5 / 2) := Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  exact ⟨φ, ⟨hφ0, hφ1, hφ, hne⟩, fun ψ hψ => huniq ψ ⟨hψ.1, hψ.2.1, hψ.2.2.1⟩⟩

/-- With equal means `3` and `3` the maximizer is the stationary distribution `(1/2, 1/2)`. -/
example (φ : Fin 2 → ℝ) (hφ0 : ∀ i, 0 ≤ φ i) (hφ1 : ∑ i, φ i = 1)
    (hφ : ((∑ i, φ i * Real.log (![3, 3] i) : ℝ) : EReal) - rateFunction D2 φ = Real.log 3) :
    φ = ![1 / 2, 1 / 2] := by
  have hm : ∀ i, 0 < (![3, 3] : Fin 2 → ℝ) i := fun i => by fin_cases i <;> norm_num
  have heig : (diagonal ![3, 3] * D2) *ᵥ ![1, 1] = (3 : ℝ) • ![1, 1] := by
    ext i
    fin_cases i <;> norm_num [D2, mulVec, dotProduct, diagonal_mul, Fin.sum_univ_two]
  exact (eq_stationary_iff D2_isIrreducible D2_stochastic hm
    (fun i => by fin_cases i <;> norm_num) heig (fun i => by fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two]) D2_stationary hφ0 hφ1 hφ).2.2
    fun i j => by fin_cases i <;> fin_cases j <;> rfl

/-! ### The counterexample with three patches -/

/-- Dispersal `1 → 2`, `2 → 3`, and `3 → 1` or `3 → 2` with probability `1/2` each. -/
private noncomputable def D3 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 1; 1 / 2, 1 / 2, 0]

/-- Mean offspring numbers `1`, `2` and `1/2`. -/
private noncomputable def m3 : Fin 3 → ℝ := ![1, 2, 1 / 2]

/-- The stationary distribution of `D3`. -/
private noncomputable def u3 : Fin 3 → ℝ := ![1 / 5, 2 / 5, 2 / 5]

/-- `D3` is primitive (its fifth power has positive entries), so irreducible and aperiodic. -/
private theorem D3_isPrimitive : D3.IsPrimitive := by
  refine ⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num [D3], 5, by norm_num,
    fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [D3, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]

private theorem D3_stochastic : ∀ i, ∑ j, D3 i j = 1 := fun i => by
  fin_cases i <;> norm_num [D3, Fin.sum_univ_three]

private theorem u3_stationary : u3 ᵥ* D3 = u3 := by
  ext j
  fin_cases j <;> norm_num [D3, u3, vecMul, dotProduct, Fin.sum_univ_three]

private theorem m3_eigen :
    (diagonal m3 * D3) *ᵥ ![1, 1, 1 / 2] = (1 : ℝ) • ![1, 1, 1 / 2] := by
  ext i
  fin_cases i <;> norm_num [D3, m3, mulVec, dotProduct, diagonal_mul, Fin.sum_univ_three]

/-- **The "only if" direction of the source's last claim fails.** The means `(1, 2, 1/2)` are not
all equal, yet the stationary distribution `(1/5, 2/5, 2/5)` of the irreducible, aperiodic `D3`
attains the maximum `log 1 = 0` of `R - I`, so it is the unique maximizer. -/
example : (¬ ∀ i j, m3 i = m3 j) ∧
    ((∑ i, u3 i * Real.log (m3 i) : ℝ) : EReal) - rateFunction D3 u3 = Real.log 1 := by
  have hD := D3_isPrimitive.isIrreducible
  have hm : ∀ i, 0 < m3 i := fun i => by fin_cases i <;> norm_num [m3]
  have hx : ∀ i, 0 < (![1, 1, 1 / 2] : Fin 3 → ℝ) i := fun i => by fin_cases i <;> norm_num
  refine ⟨fun h => by have := h 0 1; norm_num [m3] at this, ?_⟩
  obtain ⟨φ, ⟨hφ0, hφ1, hφ⟩, -⟩ := existsUnique_reward_sub_rateFunction_eq hD hm hx m3_eigen
  have hR : ∑ i, u3 i * Real.log (m3 i) = Real.log 1 := by
    have h2 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
    simp only [Fin.sum_univ_three, u3, m3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.log_one, h2]
    ring
  have hu : φ = u3 := ((eq_stationary_iff hD D3_stochastic hm hx m3_eigen
    (fun i => by fin_cases i <;> norm_num [u3]) (by norm_num [u3, Fin.sum_univ_three])
    u3_stationary hφ0 hφ1 hφ).2.1).2 hR
  rw [← hu]
  exact hφ

end MathlibExtTest.LinearAlgebra.Matrix.PerronRootVariational
