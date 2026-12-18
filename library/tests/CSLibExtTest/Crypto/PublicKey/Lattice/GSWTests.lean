/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PublicKey.Lattice.GSW
import CSLibExt.Crypto.PublicKey.Lattice.HalfModulusBitDecoding
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Notation

namespace Cslib.Crypto.PublicKey.Lattice.GSW.Tests

open scoped Matrix

/-! ## Keys -/

-- The secret vector puts `1` first and negates `t`: `-3 = 1` modulo `4`.
example : secretVector (w := 2) ![3] = ![1, 1] := by decide

-- The public matrix is `[B t + e | B]`: `2 * 3 + 1 = 3` modulo `4`.
example : publicMatrix (w := 2) !![2] ![3] ![1] = !![3, 2] := by decide

-- With no columns in `B` (`n = 0`), the public matrix is the error column itself.
example : publicMatrix (w := 3) (n := 0) !![; ] ![] ![5] = !![5] := by decide

-- `A s = e` on the example above.
example : publicMatrix (w := 2) !![2] ![3] ![1] *ᵥ secretVector ![3] = ![1] :=
  publicMatrix_mulVec_secretVector _ _ _

/-! ## Bit decomposition -/

-- Each row is decomposed least significant bit first: `3 = 1 + 2` and `2 = 0 + 2`.
example (j : Fin 2) (b : Fin 2) :
    bitDecompRows (w := 2) (!![3, 2] : Matrix (Fin 1) (Fin 2) (ZMod (2 ^ 2))) 0 (j, b) =
      (![![1, 1], ![0, 1]] : Fin 2 → Fin 2 → ZMod (2 ^ 2)) j b := by
  simp only [bitDecompRows, Matrix.of_apply, bitDecomp_apply]
  fin_cases j <;> fin_cases b <;> decide

-- `G⁻¹(M) Gᵀ = M`.
example (M : Matrix (Fin 3) (Fin 2) (ZMod (2 ^ 3))) :
    bitDecompRows M * (gadgetMatrix 2 3)ᵀ = M :=
  bitDecompRows_mul_transpose_gadgetMatrix M

/-! ## Encryption and decryption -/

-- At `q = 8`, `n = 0`, one sample with error `1` and all coins set, both bits decrypt correctly:
-- the decoded value is `4 μ + 1`.
example (μ : ZMod 2) :
    decrypt (secretVector ![])
      (encryptWith (publicMatrix (w := 3) (n := 0) !![; ] ![] ![1]) μ fun _ _ ↦ true) = μ := by
  unfold encryptWith
  rw [decrypt_bitDecompRows (by norm_num),
    (half_modulus_bit_decoding (ι := Unit) (by norm_num : 1 ≤ 3)).1]
  simp [dotProduct, Matrix.mul_apply, gadgetMatrix_apply, publicMatrix, secretVector]
  revert μ
  decide

-- An error of `2 = q / 4` is decoded as `1` under the tie rule, so the bit `0` is lost.
example :
    decrypt (secretVector ![])
      (encryptWith (publicMatrix (w := 3) (n := 0) !![; ] ![] ![2]) 0 fun _ _ ↦ true) = 1 := by
  unfold encryptWith
  rw [decrypt_bitDecompRows (by norm_num),
    (half_modulus_bit_decoding (ι := Unit) (by norm_num : 1 ≤ 3)).1]
  simp [dotProduct, Matrix.mul_apply, publicMatrix, secretVector]
  decide

-- At width `w = 0` decryption returns `0`.
example (s : Fin 1 → ZMod (2 ^ 0)) (C : Matrix (Fin 1 × Fin 0) (Fin 1 × Fin 0) (ZMod (2 ^ 0))) :
    decrypt s C = 0 := by
  simp [decrypt]

-- The approximate eigenvector relation on the noisy example.
example (μ : ZMod 2) (R : Matrix (Fin 1 × Fin 3) (Fin 1) Bool) :
    encryptWith (publicMatrix (w := 3) (n := 0) !![; ] ![] ![1]) μ R *ᵥ
        ((gadgetMatrix 1 3)ᵀ *ᵥ secretVector ![]) =
      ((μ.val : ℕ) : ZMod (2 ^ 3)) • ((gadgetMatrix 1 3)ᵀ *ᵥ secretVector ![]) +
        R.map (fun b ↦ ((b.toNat : ℕ) : ZMod (2 ^ 3))) *ᵥ ![1] :=
  encryptWith_mulVec_transpose_gadgetMatrix_mulVec_secretVector _ _ _ μ R

/-! ## Constants and NAND -/

-- The constant ciphertexts decrypt to their bits: the decoded value is `2 μ`.
example (μ : ZMod 2) (t : Fin 1 → ZMod (2 ^ 2)) : decrypt (secretVector t) (const μ) = μ := by
  rw [const, decrypt_bitDecompRows (by norm_num),
    (half_modulus_bit_decoding (ι := Unit) (by norm_num : 1 ≤ 2)).1]
  simp [dotProduct, gadgetMatrix_apply, secretVector]
  revert μ
  decide

-- NAND of noiseless constants is the noiseless constant of the NAND, on all four inputs.
example (μ₁ μ₂ : ZMod 2) :
    nand (const μ₁) (const μ₂) =
      (const (1 - μ₁ * μ₂) : Matrix (Fin 1 × Fin 2) _ (ZMod (2 ^ 2))) := by
  simp only [nand, const, Matrix.mul_assoc, bitDecompRows_mul_transpose_gadgetMatrix,
    Matrix.mul_smul, smul_smul]
  congr 1
  rw [show (((1 - μ₁ * μ₂).val : ℕ) : ZMod (2 ^ 2)) = 1 - (μ₂.val : ℕ) * (μ₁.val : ℕ) by
    fin_cases μ₁ <;> fin_cases μ₂ <;> decide, sub_smul, one_smul]

-- The constant ciphertext is an encryption with zero coins, for any public matrix.
example (A : Matrix (Fin 2) (Fin 1) (ZMod (2 ^ 2))) (μ : ZMod 2) :
    (const μ : Matrix (Fin 1 × Fin 2) _ _) = encryptWith A μ fun _ _ ↦ false :=
  const_eq_encryptWith A μ

end Cslib.Crypto.PublicKey.Lattice.GSW.Tests
