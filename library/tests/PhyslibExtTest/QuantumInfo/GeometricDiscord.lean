/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.GeometricDiscord

noncomputable section
open Matrix PhyslibExt.QuantumInfo.GeometricDiscord
open scoped Matrix MatrixOrder ComplexOrder Kronecker
namespace PhyslibExtTest.QuantumInfo.GeometricDiscord

private abbrev B := Qubit × Qubit
private abbrev M := Matrix B B ℂ
private abbrev V := Fin 3 → ℝ
private abbrev R := Matrix (Fin 3) (Fin 3) ℝ
private abbrev σ : Fin 3 → Matrix Qubit Qubit ℂ := ![Qubit.X.val, Qubit.Y.val, Qubit.Z.val]
/-- Amplitudes on the left branch, without normalization. -/
private def v (bell : Bool) (p : B) : ℂ :=
  if p = (0, 0) then 1 else if bell ∧ p = (1, 1) then Complex.I else 0
/-- A plus state on Alice, paired with Bob's second basis state. -/
private def w (p : B) : ℂ := if p.2 = 1 then 1 else 0
private def raw (bell : Bool) : M := (1 / 2 : ℝ) • vecMulVec (v bell) (star (v bell)) +
  (if bell then 0 else 1 / 4 : ℝ) • vecMulVec w (star w)
private lemma pos (b) : (raw b).PosSemidef := by
  apply PosSemidef.add ((PosSemidef.outer_self_conj _).smul (show 0 ≤ (1 / 2 : ℝ) by norm_num))
  apply (PosSemidef.outer_self_conj _).smul; cases b <;> norm_num
private def state (b : Bool) : MState B where
  M := ⟨raw b, (pos b).1⟩
  nonneg := HermitianMat.zero_le_iff.mpr (pos b)
  tr := by change (raw b).trace.re = 1; cases b <;> norm_num [raw, Matrix.trace, Fin.sum_univ_two,
             Fintype.sum_prod_type, v, w, vecMulVec_apply, Complex.real_smul, Complex.I_sq]
private abbrev alice (b : Bool) : V := fun i ↦ ((state b).m * (σ i ⊗ₖ 1)).trace.re
private abbrev tensor (b : Bool) : R := of fun i j ↦ ((state b).m * (σ i ⊗ₖ σ j)).trace.re
private abbrev spectrum (b : Bool) : V := if b then ![1, 1, 1] else ![1 / 2, 0, 1 / 2]

private lemma data (b : Bool) : vecMulVec (alice b) (alice b) + tensor b * (tensor b)ᵀ =
    diagonal (spectrum b) := by
  have a : alice b = if b then 0 else ![1 / 2, 0, 1 / 2] := by
    ext i; cases b <;> fin_cases i <;>
      norm_num [alice, state, MState.m, raw, σ, Qubit.X, Qubit.Y, Qubit.Z,
        Matrix.trace, Matrix.mul_apply,
        Fin.sum_univ_two, Fintype.sum_prod_type, Matrix.one_apply, kroneckerMap_apply, v, w,
        vecMulVec_apply, Complex.real_smul, Complex.I_sq]
  have t : tensor b = if b then !![0, 1, 0; 1, 0, 0; 0, 0, 1] else
      !![0, 0, -1 / 2; 0, 0, 0; 0, 0, 1 / 2] := by
    ext i j; cases b <;> fin_cases i <;> fin_cases j <;>
      norm_num [tensor, state, MState.m, raw, σ, Qubit.X, Qubit.Y, Qubit.Z,
        Matrix.trace, Matrix.mul_apply,
        Fin.sum_univ_two, Fintype.sum_prod_type, kroneckerMap_apply, v, w, vecMulVec_apply,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.I_sq]
  rw [a, t]; ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, vecMulVec_apply]
  cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [spectrum, diagonal_apply, Fin.sum_univ_three]

private lemma top_diag (d : V) (h : (diagonal d).IsHermitian) (i : Fin 3) (hd : ∀ j, d j ≤ d i) :
    Finset.univ.sup' Finset.univ_nonempty h.eigenvalues = d i := by
  let top := Finset.univ.sup' Finset.univ_nonempty h.eigenvalues
  have dom (a : ℝ) : diagonal d ≤ a • (1 : R) ↔ ∀ j, d j ≤ a := by
    have sub : a • (1 : R) - diagonal d = diagonal (fun j ↦ a - d j) := by
      ext j k; by_cases e : j = k <;> simp [e]
    rw [← sub_nonneg, Matrix.nonneg_iff_posSemidef, sub, posSemidef_diagonal_iff]; simp [sub_nonneg]
  apply le_antisymm
  · apply Finset.sup'_le; intro j _
    exact (Matrix.PosSemidef.le_smul_one_of_eigenvalues_iff h _).mpr ((dom _).mpr hd) j
  · exact (dom top).mp ((Matrix.PosSemidef.le_smul_one_of_eigenvalues_iff h _).mp
    (fun j ↦ Finset.le_sup' _ (Finset.mem_univ j))) i

private def distances (b : Bool) := {d : ℝ | ∃ χ : MState B, ClassicalOnAlice χ ∧
  d = (((state b).m - χ.m) * ((state b).m - χ.m)).trace.re}
private lemma values (b : Bool) : IsLeast (distances b) (if b then 1 / 2 else 1 / 8) := by
  let K := vecMulVec (alice b) (alice b) + tensor b * (tensor b)ᵀ
  have hk : K.IsHermitian :=
    (PosSemidef.outer_self_conj _).1.add (posSemidef_self_mul_conjTranspose _).1
  have h := (isLeast_sqDistance (state b)).1
  change IsLeast (distances b)
    ((K.trace - Finset.univ.sup' Finset.univ_nonempty hk.eigenvalues) / 4) at h
  have calcTop (L : R) (hl : L.IsHermitian) (e : L = diagonal (spectrum b)) :
      Finset.univ.sup' Finset.univ_nonempty hl.eigenvalues = spectrum b 0 := by
    subst L; exact top_diag _ _ 0 (fun j ↦ by cases b <;> fin_cases j <;> norm_num [spectrum])
  rw [calcTop K hk (data b), show K = diagonal (spectrum b) from data b] at h
  cases b <;> norm_num [Matrix.trace, spectrum, Fin.sum_univ_three] at h ⊢ <;> exact h

-- The relative phase makes the Bell correlation tensor non-diagonal. No extra factor of two.
example : IsLeast (distances true) (1 / 2) := values true

-- The separable mixture of |00⟩ and |+1⟩ still has nonzero discord on Alice. Its top eigenspace
-- is two-dimensional, and omitting the local Bloch contribution would give the wrong answer.
example : IsLeast (distances false) (1 / 8) := values false

end PhyslibExtTest.QuantumInfo.GeometricDiscord
