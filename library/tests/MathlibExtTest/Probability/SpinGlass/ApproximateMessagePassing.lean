/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.SpinGlass.ApproximateMessagePassing

/-!
# Tests for approximate message passing

Checks that the two AMP iterations unfold as their docstrings say.

* The first symmetric step carries no Onsager term, and with identity denoisers on `n ≥ 1`
  coordinates the Onsager coefficient is `1`, so symmetric AMP is the three-term recursion
  `x^{t+2} = W x^{t+1} - x^t`.
* The compressed-sensing iteration starts from `x^0 = 0` and `r^0 = y`, and its first step is
  `x^1 = η_0(Aᵀ y)` with the residual `r^1` of the Donoho–Maleki–Montanari recursion.
-/

@[expose] public section

namespace MathlibExtTest.Probability.ApproximateMessagePassing

open Matrix MathlibExt.Probability.ApproximateMessagePassing

/-- The first symmetric AMP step carries no Onsager term: `x^1 = W f_0(x^0)`. -/
theorem symmetricAMP_one {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (f : ℕ → ℝ → ℝ)
    (x₀ : Fin n → ℝ) : symmetricAMP W f x₀ 1 = W *ᵥ fun i => f 0 (x₀ i) := by
  rw [symmetricAMP]

/-- With identity denoisers on `n ≥ 1` coordinates the Onsager coefficient is `1`, so symmetric
AMP is the three-term recursion `x^{t+2} = W x^{t+1} - x^t`. -/
theorem symmetricAMP_id {n : ℕ} [NeZero n] (W : Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin n → ℝ)
    (t : ℕ) :
    symmetricAMP W (fun _ => id) x₀ (t + 2) =
      W *ᵥ symmetricAMP W (fun _ => id) x₀ (t + 1) - symmetricAMP W (fun _ => id) x₀ t := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [symmetricAMP]
  have hd : ∀ x : ℝ, deriv (id : ℝ → ℝ) x = 1 := fun x => deriv_id x
  simp only [id_eq, hd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, inv_mul_cancel₀ hn, one_smul]

/-- The compressed-sensing iteration starts from `x^0 = 0` and `r^0 = y`. -/
theorem compressedSensingAMP_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (η : ℕ → ℝ → ℝ) (δ : ℝ) : compressedSensingAMP A y η δ 0 = (0, y) := by
  rw [compressedSensingAMP]

/-- The first compressed-sensing step: `x^1 = η_0(Aᵀ y)` and
`r^1 = y - A x^1 + (1 / δ) (1 / n) ∑_i η_0'((Aᵀ y)_i) y`. -/
theorem compressedSensingAMP_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (η : ℕ → ℝ → ℝ) (δ : ℝ) :
    compressedSensingAMP A y η δ 1 =
      (fun i => η 0 ((Aᵀ *ᵥ y) i),
        y - A *ᵥ (fun i => η 0 ((Aᵀ *ᵥ y) i)) +
          ((1 / δ) * ((n : ℝ)⁻¹ * ∑ i, deriv (η 0) ((Aᵀ *ᵥ y) i))) • y) := by
  rw [compressedSensingAMP, compressedSensingAMP_zero]
  simp

end MathlibExtTest.Probability.ApproximateMessagePassing
