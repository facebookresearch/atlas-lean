/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Regression.RecursiveLSTD

/-!
# Tests for recursive LSTD

* With `u = φ` and `r_k = y_{k+1}`, `recursiveLSTD` is `rls`, recursive least squares.
* The LSTD form of `recursiveLSTD_eq`: `P_0 = δ⁻¹ I`, `θ_0 = 0` and `u_k = φ_k - γ φ'_k`.
* One step with one feature, computed by hand.
-/

@[expose] public section

open Matrix MathlibExt.Analysis.Control.RecursiveLeastSquares Cslib.MachineLearning.RecursiveLSTD

namespace CSLibExtTest.MachineLearning.Regression.RecursiveLSTD

/-- With `u = φ` and `r_k = y_{k+1}`, recursive LSTD is recursive least squares. -/
example (φ : ℕ → Fin 2 → ℝ) (y : ℕ → ℝ) (θ₀ : Fin 2 → ℝ) (P₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (t : ℕ) : recursiveLSTD φ φ (fun k => y (k + 1)) θ₀ P₀ t = rls φ y θ₀ P₀ t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [recursiveLSTD, rls, ih]; rfl

/-- The LSTD form: with `u_k = φ_k - γ φ'_k`, `P_0 = δ⁻¹ I` (`δ ≠ 0`) and `θ_0 = 0`, the
estimate is `(δ I + ∑_{k<t} φ_k (φ_k - γ φ'_k)ᵀ)⁻¹ ∑_{k<t} r_k φ_k` whenever these matrices are
invertible. -/
example (φ φ' : ℕ → Fin 2 → ℝ) (r : ℕ → ℝ) (γ δ : ℝ) (hδ : δ ≠ 0) (t : ℕ)
    (hA : ∀ k ≤ t, IsUnit (δ • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      ∑ j ∈ Finset.range k, vecMulVec (φ j) (φ j - γ • φ' j)).det) :
    (recursiveLSTD φ (fun k => φ k - γ • φ' k) r 0 (δ⁻¹ • 1) t).1 =
      (δ • 1 + ∑ k ∈ Finset.range t, vecMulVec (φ k) (φ k - γ • φ' k))⁻¹ *ᵥ
        ∑ k ∈ Finset.range t, r k • φ k := by
  have hinv : (δ⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = δ • 1 :=
    inv_eq_right_inv (by rw [smul_mul_smul, Matrix.one_mul, inv_mul_cancel₀ hδ, one_smul])
  have h := (recursiveLSTD_eq φ (fun k => φ k - γ • φ' k) r 0 (δ⁻¹ • 1) t
    fun k hk => by rw [hinv]; exact hA k hk).2
  rwa [hinv, mulVec_zero, zero_add] at h

/-- One step with one feature: `φ_0 = φ'_0 = 1`, `γ = 1/2`, `r_0 = 1`, `P_0 = 1` and `θ_0 = 0`
give `θ_1 = 2/3`, the solution of `(1 + (1 - 1/2)) θ = 1`. -/
example : (recursiveLSTD (fun _ _ => (1 : ℝ)) (fun _ _ => 1 - 1 / 2) (fun _ => 1) 0
    (1 : Matrix (Fin 1) (Fin 1) ℝ) 1).1 = fun _ => 2 / 3 := by
  ext i
  simp [recursiveLSTD, mulVec, dotProduct]
  norm_num

end CSLibExtTest.MachineLearning.Regression.RecursiveLSTD
