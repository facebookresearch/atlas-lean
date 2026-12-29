/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Abel

/-!
# A dual frame compensating for erased coefficients

Split a full-column-rank analysis matrix into erased and surviving rows. Inverting a matrix
indexed by just the erased rows corrects the surviving columns of the canonical dual.
-/

open scoped ComplexOrder

namespace Matrix.FrameErasure

private lemma gram_unit {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : IsUnit (Aᴴ * A) ↔ Function.Injective A.mulVec := by
  rw [← mulVec_injective_iff_isUnit]
  change Function.Injective (Aᴴ * A).mulVecLin ↔ Function.Injective A.mulVecLin
  rw [← LinearMap.ker_eq_bot, ← LinearMap.ker_eq_bot, ker_mulVecLin_conjTranspose_mul_self]

/-- **An erased-block inverse gives exact reconstruction from the surviving frame coefficients.**

Let $U$ be the analysis matrix of a finite complex frame. Write $E$ for its erased rows and
$C$ for its surviving rows. Set $G=U^*U=E^*E+C^*C$ and write $Y_E=G^{-1}E^*$,
$Y_C=G^{-1}C^*$ for the corresponding columns of the original canonical dual synthesis.
The surviving rows still determine every signal if and only if $H=I-EY_E$ is invertible.
This is also equivalent to the existence of a synthesis matrix that is a left inverse of $C$.

When $H$ is invertible, the corrected synthesis matrix satisfies

$$R=Y_C+Y_EH^{-1}EY_C=(I-Y_EE)^{-1}Y_C=(C^*C)^{-1}C^*.$$

In particular $RC=I$. Filling the erased synthesis columns with zero gives a dual for the
original frame, so reconstruction does not require the erased coefficients.

Source: L. Arambašić and D. Bakić, *Expansions from frame coefficients with erasures*,
[arXiv:1602.01656v1](https://arxiv.org/pdf/1602.01656v1#page=10) (2016), Lemma 2.5, pp. 8–9;
Theorem 2.6 (23)–(24), pp. 9–10; (26)–(27), p. 13; Lemma 3.1 and Theorem 3.2 (28), pp. 14–15;
published as *Dual frames compensating for erasures*, Glas. Mat. Ser. III 52 (2017), no. 1,
131–146, [DOI](https://doi.org/10.3336/gm.52.1.10). Remark 2.7(c), p. 10, credits the
finite-frame case of Lemma 2.5 to D. Han and W. Sun, *Reconstruction of signals from frame
coefficients with erasures at unknown locations*, IEEE Trans. Inform. Theory 60 (2014), no. 7,
4013–4025, Lemma 2.3 (not read; unverified). This is the finite matrix form; the identity with
the surviving canonical synthesis and the empty-block cases are proved here. -/
public theorem survives_iff_and_compensating_dual {n e c : ℕ} (E : Matrix (Fin e) (Fin n) ℂ)
    (C : Matrix (Fin c) (Fin n) ℂ) (hu : Function.Injective (fromRows E C).mulVec) :
    let G := Eᴴ * E + Cᴴ * C
    let Y := G⁻¹ * Eᴴ
    let V := G⁻¹ * Cᴴ
    let H := 1 - E * Y
    let D := 1 - Y * E
    let R := V + Y * H⁻¹ * E * V
    (Function.Injective C.mulVec ↔ IsUnit H) ∧
      (Function.Injective C.mulVec ↔ ∃ L : Matrix (Fin n) (Fin c) ℂ, L * C = 1) ∧
      (IsUnit H → R = D⁻¹ * V ∧ R = (Cᴴ * C)⁻¹ * Cᴴ ∧ R * C = 1 ∧
        fromCols (0 : Matrix (Fin n) (Fin e) ℂ) R * fromRows E C = 1) := by
  dsimp only
  let G := Eᴴ * E + Cᴴ * C
  let Y := G⁻¹ * Eᴴ; let V := G⁻¹ * Cᴴ
  let H := 1 - E * Y; let D := 1 - Y * E
  let R := V + Y * H⁻¹ * E * V
  have g := (gram_unit _).2 hu
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows] at g
  have gd : IsUnit G.det := (isUnit_iff_isUnit_det _).mp g
  have identity : Y * E + V * C = 1 := by
    dsimp only [Y, V]; rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add]
    exact nonsing_inv_mul _ gd
  -- Removing the erased columns and rows leaves a scaled copy of the surviving Gram matrix.
  have d_eq : D = V * C := by dsimp only [D]; rw [← identity, add_sub_cancel_left]
  have d_gram : D = G⁻¹ * (Cᴴ * C) := by rw [d_eq]; exact Matrix.mul_assoc ..
  have equiv : IsUnit D ↔ IsUnit H := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det]; exact (det_one_sub_mul_comm Y E) ▸ Iff.rfl
  have ok : Function.Injective C.mulVec ↔ IsUnit H := by
    rw [← equiv, d_gram, ← gram_unit C, isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, det_mul,
      IsUnit.mul_iff]
    exact (and_iff_right (G.isUnit_nonsing_inv_det gd)).symm
  refine ⟨ok, ⟨?_, ?_⟩, ?_⟩
  · intro hc; refine ⟨(Cᴴ * C)⁻¹ * Cᴴ, ?_⟩; rw [Matrix.mul_assoc]
    exact nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp ((gram_unit C).mpr hc))
  · rintro ⟨L, hL⟩ x y heq
    have eq := congrArg L.mulVec heq; simpa only [mulVec_mulVec, hL, one_mulVec] using eq
  · intro hH
    have dd := (isUnit_iff_isUnit_det _).mp (equiv.mpr hH)
    have hj : IsUnit ((1 : Matrix (Fin e) (Fin e) ℂ)⁻¹ +
        E * (1 : Matrix (Fin n) (Fin n) ℂ)⁻¹ * (-Y)) := by
      simpa [H, sub_eq_add_neg] using hH
    have fix : (1 : Matrix (Fin n) (Fin n) ℂ) + Y * H⁻¹ * E = D⁻¹ := by
      have w := Matrix.add_mul_mul_inv_eq_sub (1 : Matrix (Fin n) (Fin n) ℂ) (-Y)
        (1 : Matrix (Fin e) (Fin e) ℂ) E isUnit_one isUnit_one hj
      simpa [D, H, sub_eq_add_neg] using w.symm
    have rf : R = D⁻¹ * V := by rw [← fix, Matrix.add_mul, Matrix.one_mul]
    have cg := (isUnit_iff_isUnit_det _).mp ((gram_unit C).mpr (ok.mpr hH))
    have cv : D * ((Cᴴ * C)⁻¹ * Cᴴ) = V := by
      rw [d_gram, ← Matrix.mul_assoc _ _ Cᴴ, Matrix.mul_nonsing_inv_cancel_right _ _ cg]
    have rc : R * C = 1 := by rw [rf, Matrix.mul_assoc, ← d_eq, nonsing_inv_mul _ dd]
    refine ⟨rf, ?_, rc, ?_⟩
    · change R = (Cᴴ * C)⁻¹ * Cᴴ; rw [rf, ← cv, Matrix.nonsing_inv_mul_cancel_left _ _ dd]
    · rw [fromCols_mul_fromRows, Matrix.zero_mul, zero_add, rc]

end Matrix.FrameErasure
