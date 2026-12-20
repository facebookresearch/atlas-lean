/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-!
# Elasticities of matrix population models

For a nonempty nonnegative primitive projection matrix with positive left and right eigenvectors,
the entrywise elasticities of the associated eigenvalue sum to one. This is an algebraic result:
primitivity rules out a zero eigenvalue here, and the eigenvector equations give the numerator
that cancels the normalization. No differentiability result is needed.

## References

* Hans de Kroon, Anton Plaisier, Jan van Groenendael, and Hal Caswell, *Elasticity: The Relative
  Contribution of Demographic Parameters to Population Growth Rate*, Ecology 67(5) (1986),
  1427–1431.
* James Holland Jones, *Notes on Fitness Sensitivities*, Stanford University (2023), §1.9, p. 10.
-/

public section

namespace Domains.Biology.Ecology.MatrixPopulationElasticity

open Matrix

variable {n : ℕ}

/-- **Elasticities sum to one** (de Kroon et al. 1986; Jones 2023, §1.9). Let `n ≥ 1` and let
`A = (a_ij)` be a nonnegative primitive `n × n` matrix (some positive power of `A` has all
entries positive), and let `lam` be its dominant eigenvalue, given by a right eigenvector `w`
(`A w = lam w`) and a left eigenvector `v` (`vᵀ A = lam vᵀ`) whose entries are all positive; by
the Perron–Frobenius theorem no other eigenvalue has such an eigenvector. Then the elasticities
`e_ij = (a_ij / lam) · v_i w_j / ⟨v, w⟩` satisfy `∑_{i,j} e_ij = 1`.

Sources: Jones, "Notes on Fitness Sensitivities" (2023), §§1.3, 1.4, 1.5.1, 1.8 and 1.9;
de Kroon, Plaisier, van Groenendael and Caswell (1986). -/
theorem sum_elasticities (hn : 0 < n) (a : Fin n → Fin n → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) (hprim : ∃ k : ℕ, 0 < k ∧ ∀ i j, 0 < (Matrix.of a ^ k) i j)
    (lam : ℝ) (w v : Fin n → ℝ) (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i)
    (hAw : Matrix.of a *ᵥ w = lam • w) (hvA : v ᵥ* Matrix.of a = lam • v) :
    ∑ i, ∑ j, a i j / lam * (v i * w j / (v ⬝ᵥ w)) = 1 := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hLam_nonneg : 0 ≤ lam := by
    have h : 0 ≤ (Matrix.of a *ᵥ w) i₀ := by
      rw [Matrix.mulVec_apply_eq_sum]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha i₀ j) (hw j).le
    rw [hAw, Pi.smul_apply, smul_eq_mul] at h
    exact nonneg_of_mul_nonneg_left h (hw i₀)
  have hLam : lam ≠ 0 := by
    intro h
    have hzero : Matrix.of a *ᵥ w = 0 := by simpa [h] using hAw
    obtain ⟨k, hk, hpos⟩ := hprim
    cases k with
    | zero => omega
    | succ k =>
      have hpow : (Matrix.of a ^ (k + 1)) *ᵥ w = 0 := by
        rw [pow_succ, ← Matrix.mulVec_mulVec, hzero, Matrix.mulVec_zero]
      have hrow : 0 < ((Matrix.of a ^ (k + 1)) *ᵥ w) i₀ := by
        rw [Matrix.mulVec_apply_eq_sum]
        exact Finset.sum_pos (fun j _ ↦ mul_pos (hpos i₀ j) (hw j)) ⟨i₀, Finset.mem_univ _⟩
      simp [hpow] at hrow
  have hdot : 0 < v ⬝ᵥ w :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hv i) (hw i)) ⟨i₀, Finset.mem_univ _⟩
  calc
    _ = (v ⬝ᵥ (Matrix.of a *ᵥ w)) / (lam * (v ⬝ᵥ w)) := by
      change _ = (∑ i, v i * (Matrix.of a *ᵥ w) i) / (lam * (v ⬝ᵥ w))
      simp only [Matrix.mulVec_apply_eq_sum, Matrix.of_apply, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [div_mul_div_comm]
      ring
    _ = 1 := by
      rw [Matrix.dotProduct_mulVec, hvA, smul_dotProduct, smul_eq_mul,
        div_self (mul_pos (lt_of_le_of_ne hLam_nonneg hLam.symm) hdot).ne']

end Domains.Biology.Ecology.MatrixPopulationElasticity
