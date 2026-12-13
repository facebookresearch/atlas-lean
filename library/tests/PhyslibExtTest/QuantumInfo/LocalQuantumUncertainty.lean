/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.LocalQuantumUncertainty

noncomputable section
open Matrix PhyslibExt.QuantumInfo.LocalQuantumUncertainty
open scoped Matrix MatrixOrder ComplexOrder Kronecker
namespace PhyslibExtTest.QuantumInfo.LocalQuantumUncertainty

/-- The Alice block algebra. -/
private abbrev Q := Matrix Qubit Qubit ℂ
/-- Bob has three orthogonal flags. -/
private abbrev B := Fin 3
/-- Computational projector for a single flag. -/
private abbrev F (k : B) : Matrix B B ℂ := diagonal (Pi.single k 1)
/-- A joint operator with blocks supported at flags 0 and 2; either block may vanish. -/
private abbrev block (a b : Q) := a ⊗ₖ F 0 + b ⊗ₖ F 2
private lemma fp (k : B) : (F k).PosSemidef :=
  PosSemidef.diagonal (by intro j; simp [Pi.single_apply]; split_ifs <;> simp)
private lemma ff (j k : B) : F j * F k = if j = k then F j else 0 := by
  ext a b; fin_cases j <;> fin_cases k <;> fin_cases a <;> fin_cases b <;>
    norm_num [F, diagonal_mul_diagonal, Pi.single_apply, diagonal_apply]
private lemma bm (a b c d : Q) : block a b * block c d = block (a * c) (b * d) := by
  unfold block; simp only [Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul, ff]; norm_num
private lemma bl (a b c : Q) : block a b * (c ⊗ₖ (1 : Matrix B B ℂ)) = block (a * c) (b * c) := by
  simp [block, Matrix.add_mul, ← mul_kronecker_mul]
private lemma bt (a b : Q) : (block a b).trace = a.trace + b.trace := by
  simp [block, trace_kronecker]

-- Two orthogonal qutrit flags carry distinct pure states on Alice: the Z-plus and Y-plus
-- states with weights 9/25 and 16/25. The remaining flag 1 has zero weight.
/-- First block of the positive square root. -/
private abbrev a : Q := !![3 / 5, 0; 0, 0]
/-- Last block of the positive square root. -/
private abbrev b : Q := !![2 / 5, -2 * Complex.I / 5; 2 * Complex.I / 5, 2 / 5]
private lemma pos : (block a b).PosSemidef := by
  have x : a = (5 / 3 : ℝ) • (a * aᴴ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [a, Matrix.mul_apply, conjTranspose_apply, Matrix.vecMul,
        dotProduct, Fin.sum_univ_two, Complex.real_smul, map_ofNat]
  have y : b = (5 / 4 : ℝ) • (b * bᴴ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [b, Matrix.mul_apply, conjTranspose_apply, Matrix.vecMul,
        dotProduct, Fin.sum_univ_two, Complex.real_smul, map_ofNat, Complex.I_sq] <;>
      ring_nf <;> norm_num [Complex.I_sq]
  have pa : a.PosSemidef :=
    x ▸ (posSemidef_self_mul_conjTranspose a).smul (by norm_num : 0 ≤ (5 / 3 : ℝ))
  have pb : b.PosSemidef :=
    y ▸ (posSemidef_self_mul_conjTranspose b).smul (by norm_num : 0 ≤ (5 / 4 : ℝ))
  exact (pa.kronecker (fp 0)).add (pb.kronecker (fp 2))
/-- Separable mixed state with incompatible conditional qubit states. -/
private def ρ : MState (Qubit × B) :=
  let R := block a b
  have h : (R * R).PosSemidef := by
    have e := posSemidef_self_mul_conjTranspose R; rwa [pos.1.eq] at e
  ⟨⟨R * R, h.1⟩, HermitianMat.zero_le_iff.mpr h, by
    change (R * R).trace.re = 1; rw [bm, bt]
    norm_num [a, b, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_sq]⟩
private lemma root : ρ.M.sqrt.mat = block a b := by
  exact (CFC.sqrt_unique (HermitianMat.sqrt_sq ρ.nonneg)
    (HermitianMat.zero_le_iff.mp ρ.M.sqrt_nonneg).nonneg).symm.trans
    (CFC.sqrt_unique (show block a b * block a b = ρ.m from rfl) pos.nonneg)
/-- Diagonal of the test state’s Pauli matrix. -/
private abbrev D : Fin 3 → ℝ := ![0, 16 / 25, 9 / 25]
private lemma gram : pauliGram ρ = diagonal D := by
  ext i j; apply Complex.ofReal_injective; rw [pauliGram_entry]; dsimp only
  rw [root, bl, bl, bm, bt]; fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Qubit.X, Qubit.Y,
      Qubit.Z, a, b, D, diagonal_apply, Complex.I_sq] <;>
    ring_nf <;> norm_num [Complex.I_sq]

-- True mixed-state minimum: 9/25, not zero even though this mixture is separable.
example : IsLeast (localValues ρ) (9 / 25) := by
  let H := pauliGram_isHermitian ρ; let c := Finset.univ.sup' Finset.univ_nonempty H.eigenvalues
  have ub : pauliGram ρ ≤ (16 / 25 : ℝ) • 1 := by
    apply sub_nonneg.mp; apply Matrix.nonneg_iff_posSemidef.mpr
    have eq : (16 / 25 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - pauliGram ρ =
        diagonal ![16 / 25, 0, 7 / 25] := by
      rw [gram]; ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [D, diagonal_apply, Matrix.one_apply]
    rw [eq]; apply PosSemidef.diagonal; intro i; fin_cases i <;> norm_num
  have hc : c ≤ 16 / 25 := Finset.sup'_le _ _
    (fun i _ ↦ (Matrix.PosSemidef.le_smul_one_of_eigenvalues_iff H _).mpr ub i)
  have lb := (Matrix.PosSemidef.le_smul_one_of_eigenvalues_iff H c).mp
    (fun i ↦ Finset.le_sup' _ (Finset.mem_univ i))
  have dl : 0 ≤ (c • (1 : Matrix (Fin 3) (Fin 3) ℝ) - pauliGram ρ) 1 1 :=
    (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr lb)).diag_nonneg
  rw [gram] at dl; change 0 ≤ c * (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 1 - diagonal D 1 1 at dl
  simp [D] at dl; have e : 1 - c = 9 / 25 := by linarith
  rw [← e]; exact isLeast_skew ρ

-- The zero criterion also allows a missing Alice block; no division by its zero weight.
example : IsLeast (localValues (MState.pure (Ket.basis (0, 2) : Ket (Qubit × B)))) 0 := by
  apply (zero_iff_classical _).mpr
  refine ⟨1, ![1, 0], fun _ ↦ MState.pure (Ket.basis (2 : B)), ?_, ?_, ?_⟩
  · intro k; fin_cases k <;> norm_num
  · norm_num [Fin.sum_univ_two]
  · ext ⟨i, x⟩ ⟨j, y⟩; fin_cases i <;> fin_cases j <;>
      simp [MState.pure_apply, Ket.basis, Ket.apply, vecMulVec_apply,
        kroneckerMap_apply, Matrix.one_apply, Prod.ext_iff, Complex.real_smul]

end PhyslibExtTest.QuantumInfo.LocalQuantumUncertainty
