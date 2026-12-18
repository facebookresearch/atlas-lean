/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Complex.Basic

/-! # Completing the missing block of a scaled unitary matrix

The bottom-left block equation is linear in the missing block and determines it because
the given top-right block is invertible. Compatibility of the two given Gram matrices
then supplies the other block equations. For Hadamard completion the remaining issue is
entrywise modulus, not orthogonality.
-/

public section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] in
private lemma scaled_one_blocks (z : ℂ) :
    z • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) =
      fromBlocks (z • (1 : Matrix n n ℂ)) 0 0 (z • (1 : Matrix n n ℂ)) := by
  rw [← fromBlocks_one, fromBlocks_smul, smul_zero]

/-- **Unique scaled unitary completion of a square block matrix.**
Let $A,B,C$ be complex square matrices of the same finite size, with $B$ invertible.
Suppose that $AA^*+BB^*=A^*A+C^*C=sI$ for a real $s>0$. Then placing $D$ in the lower
right of the block matrix $M$ with top row $(A,B)$ and bottom row $(C,D)$ gives
$MM^*=M^*M=sI$ if and only if $D=-CA^*(B^{-1})^*$.

Source: F. Szöllősi, *Complex Hadamard matrices of order 6: a four-parameter family*,
Journal of the London Mathematical Society 85 (2012), 616–632, §2, Lemma 2.8 and equations
(18)–(20), p. 7 of arXiv:1008.0632v1 (https://arxiv.org/pdf/1008.0632v1), for three-by-three
blocks of a partial Hadamard matrix with nonvanishing three-by-three minors and $s=6$.
The version for arbitrary equal block sizes with only $B$ invertible is derived here. -/
theorem scaled_unitary_fromBlocks_iff (A B C D : Matrix n n ℂ) (s : ℝ) (hs : 0 < s)
    (hB : IsUnit B.det) (hr : A * Aᴴ + B * Bᴴ = (s : ℂ) • 1)
    (hc : Aᴴ * A + Cᴴ * C = (s : ℂ) • 1) :
    let M := fromBlocks A B C D
    (M * Mᴴ = (s : ℂ) • 1 ∧ Mᴴ * M = (s : ℂ) • 1) ↔ D = -(C * Aᴴ) * B⁻¹ᴴ := by
  have hi : Bᴴ * B⁻¹ᴴ = 1 := by rw [← conjTranspose_mul, B.nonsing_inv_mul hB, conjTranspose_one]
  have hj : B⁻¹ᴴ * Bᴴ = 1 := by rw [← conjTranspose_mul, B.mul_nonsing_inv hB, conjTranspose_one]
  have cancel (X Y : Matrix n n ℂ) (h : X * Bᴴ = Y * Bᴴ) : X = Y := by
    simpa only [Matrix.mul_assoc, hi, Matrix.mul_one] using congrArg (· * B⁻¹ᴴ) h
  dsimp only
  constructor
  · rintro ⟨h, _⟩
    rw [fromBlocks_conjTranspose, fromBlocks_multiply, scaled_one_blocks, fromBlocks_inj] at h
    have he := eq_neg_of_add_eq_zero_right h.2.2.1
    simpa only [Matrix.mul_assoc, hi, Matrix.mul_one] using congrArg (· * B⁻¹ᴴ) he
  · intro hD
    have hDB : D * Bᴴ = -(C * Aᴴ) := by rw [hD, Matrix.mul_assoc, hj, Matrix.mul_one]
    have hcross : Aᴴ * B + Cᴴ * D = 0 := by
      apply cancel
      rw [Matrix.zero_mul, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hDB, Matrix.mul_neg,
        ← Matrix.mul_assoc Cᴴ C, eq_sub_of_add_eq' hr, eq_sub_of_add_eq' hc]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_assoc]; abel
    have hcross' : Bᴴ * A + Dᴴ * C = 0 := by
      simpa only [conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose,
        conjTranspose_zero] using congrArg conjTranspose hcross
    have hlast : Bᴴ * B + Dᴴ * D = (s : ℂ) • 1 := by
      apply cancel
      rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hDB, Matrix.mul_neg,
        ← Matrix.mul_assoc Dᴴ C, eq_neg_of_add_eq_zero_right hcross', eq_sub_of_add_eq' hr]
      simp only [Matrix.mul_sub, Matrix.neg_mul, neg_neg, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]; abel
    let M := fromBlocks A B C D
    have hm : Mᴴ * M = (s : ℂ) • 1 := by
      dsimp only [M]; rw [fromBlocks_conjTranspose, fromBlocks_multiply, scaled_one_blocks,
        fromBlocks_inj]; exact ⟨hc, hcross, hcross', hlast⟩
    have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hleft : ((s : ℂ)⁻¹ • Mᴴ) * M = 1 := by
      rw [Matrix.smul_mul, hm, smul_smul, inv_mul_cancel₀ hs', one_smul]
    have hright := mul_eq_one_comm.mp hleft
    refine ⟨?_, hm⟩
    calc
      M * Mᴴ = (s : ℂ) • (M * ((s : ℂ)⁻¹ • Mᴴ)) := by
        rw [Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs', one_smul]
      _ = _ := by rw [hright]

/-- **Hadamard completion test for three prescribed square blocks.**
Suppose $A,B,C$ are $k\times k$ complex matrices, $k>0$, whose entries have modulus one,
$B$ is invertible, and $AA^*+BB^*=A^*A+C^*C=2kI$. One can complete these blocks to a
complex Hadamard matrix of order $2k$ if and only if every entry of $-CA^*(B^{-1})^*$ has
modulus one.

Source: F. Szöllősi, *Complex Hadamard matrices of order 6: a four-parameter family*,
Journal of the London Mathematical Society 85 (2012), 616–632, §2, Lemmas 2.8–2.9 and
Corollary 2.10, pp. 7–8 of arXiv:1008.0632v1 (https://arxiv.org/pdf/1008.0632v1), for
order six. The fixed-block test at arbitrary even order is derived here. -/
theorem exists_isHadamard_fromBlocks_iff [Nonempty n] (A B C : Matrix n n ℂ)
    (hB : IsUnit B.det) (hentry : ∀ i j, ‖A i j‖ = 1 ∧ ‖B i j‖ = 1 ∧ ‖C i j‖ = 1)
    (hr : A * Aᴴ + B * Bᴴ = (2 * Fintype.card n : ℂ) • 1)
    (hc : Aᴴ * A + Cᴴ * C = (2 * Fintype.card n : ℂ) • 1) :
    (∃ D, (fromBlocks A B C D).IsHadamard) ↔ ∀ i j, ‖(-(C * Aᴴ) * B⁻¹ᴴ) i j‖ = 1 := by
  have unit (z : ℂ) : z ∈ unitary ℂ ↔ ‖z‖ = 1 := by
    rw [Unitary.mem_iff_self_mul_star, RCLike.star_def, Complex.mul_conj']
    constructor
    · intro h; have e : ‖z‖ ^ 2 = 1 := by exact_mod_cast h
      nlinarith [norm_nonneg z]
    · intro h; rw [h]; norm_num
  have eqs (D : Matrix n n ℂ) := scaled_unitary_fromBlocks_iff A B C D (2 * Fintype.card n)
    (mul_pos (by norm_num) (by exact_mod_cast Fintype.card_pos : (0 : ℝ) < Fintype.card n))
    hB (by simpa using hr) (by simpa using hc)
  have hcard : (Fintype.card (n ⊕ n) : ℂ) = ((2 * Fintype.card n : ℝ) : ℂ) := by
    simp [two_mul]
  constructor
  · rintro ⟨D, hD⟩
    have he := (eqs D).mp ⟨by rw [← hcard]; exact hD.mul_conjTranspose,
      by rw [← hcard]; exact hD.conjTranspose_mul⟩
    intro i j; rw [← he]; exact (unit _).mp (hD.apply_mem (.inr i) (.inr j))
  · intro h; let D := -(C * Aᴴ) * B⁻¹ᴴ
    have hM := (eqs D).mpr rfl
    refine ⟨D, ⟨?_, by rw [hcard]; exact hM.1, by rw [hcard]; exact hM.2⟩⟩
    intro i j
    cases i with
    | inl i => cases j with
               | inl j => exact (unit _).mpr (hentry i j).1
               | inr j => exact (unit _).mpr (hentry i j).2.1
    | inr i => cases j with
               | inl j => exact (unit _).mpr (hentry i j).2.2
               | inr j => exact (unit _).mpr (h i j)

end Matrix
