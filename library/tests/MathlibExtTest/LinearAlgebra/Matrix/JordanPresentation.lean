/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.JordanPresentation
import MathlibExt.LinearAlgebra.Matrix.RealJordanForm
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NormNum

open Matrix Module MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted

-- Two blocks at 5, of lengths two and one. The columns of the first chain are numbered 2,0;
-- the last column in the numerical ordering is therefore its eigenvector, not its top vector.
private def d : Fin 2 → ℕ := ![1, 0]
private abbrev Idx := Σ i, Fin (d i + 1)
private def e : Idx ≃ Fin 3 where
  toFun x := if x.1 = 0 then (if x.2.val = 0 then 2 else 0) else 1
  invFun := ![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private abbrev A : Matrix (Fin 3) (Fin 3) ℚ := !![5, 0, 0; 0, 5, 0; 2, 0, 5]
private abbrev P : Matrix (Fin 3) (Fin 3) ℚ := !![1, 0, 0; 0, 3, 0; 0, 0, 2]
private abbrev J := reindex e e (blockDiagonal' fun i => jordanBlock (d i + 1) (5 : ℚ))

private lemma hP : IsUnit P := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_three]; norm_num [P]

private lemma intertwines : A * P = P * J := by decide +kernel

example : ∃ b : Basis Idx ℚ (Fin 3 → ℚ),
    b ⟨0, 0⟩ = ![0, 0, 2] ∧ b ⟨0, 1⟩ = ![1, 0, 0] ∧ b ⟨1, 0⟩ = ![0, 3, 0] ∧
      A.mulVecLin (b ⟨0, 1⟩) = (5 : ℚ) • b ⟨0, 1⟩ + b ⟨0, 0⟩ := by
  obtain ⟨b, hb, _, hs⟩ := (isUnit_intertwines_jordan_iff_chainBasis A P d (fun _ => 5) e).mp
    ⟨hP, intertwines⟩
  refine ⟨b, (hb _).trans ?_, (hb _).trans ?_, (hb _).trans ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact hs 0 ⟨0, by decide⟩

-- Intertwining alone is insufficient. The zero matrix intertwines, but its columns
-- cannot be the promised basis, independent of how its two Jordan blocks are labelled.
example (B : Matrix (Fin 3) (Fin 3) ℚ) :
    B * 0 = 0 * J ∧ ¬ ∃ b : Basis Idx ℚ (Fin 3 → ℚ),
      (∀ t, b t = (0 : Matrix (Fin 3) (Fin 3) ℚ).col (e t)) ∧
      (∀ i, B.mulVecLin (b ⟨i, 0⟩) = (5 : ℚ) • b ⟨i, 0⟩) ∧ ∀ i (j : Fin (d i)),
        B.mulVecLin (b ⟨i, j.succ⟩) = (5 : ℚ) • b ⟨i, j.succ⟩ + b ⟨i, j.castSucc⟩ := by
  refine ⟨by simp, fun h => ?_⟩
  have hu := ((isUnit_intertwines_jordan_iff_chainBasis B 0 d (fun _ => 5) e).mpr h).1
  exact not_isUnit_zero hu

-- The matrix presentation used for the real Jordan theorem supplies a basis with the same
-- labels, not just an unspecified Jordan basis for a matrix with the same eigenvalues.
example {n r : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (size : Fin r → ℕ) (μ : Fin r → ℂ)
    (hB : MathlibExt.LinearAlgebra.Matrix.RealJordanForm.IsComplexForm B size μ) :
    ∃ (d : Fin r → ℕ) (b : Basis (Σ i, Fin (d i + 1)) ℂ (Fin n → ℂ)),
      (∀ i, size i = d i + 1) ∧ (∀ i, (B.map Complex.ofRealHom).mulVecLin (b ⟨i, 0⟩) =
        μ i • b ⟨i, 0⟩) ∧ ∀ i (j : Fin (d i)), (B.map Complex.ofRealHom).mulVecLin (b ⟨i, j.succ⟩) =
          μ i • b ⟨i, j.succ⟩ + b ⟨i, j.castSucc⟩ := by
  obtain ⟨hd, hform⟩ := hB
  obtain ⟨d, rfl⟩ : ∃ d : Fin r → ℕ, size = fun i => d i + 1 :=
    ⟨fun i => size i - 1, funext fun i => by change size i = size i - 1 + 1; have := hd i; omega⟩
  obtain ⟨e, P, hP⟩ := hform
  obtain ⟨b, _, h₀, hs⟩ := (isUnit_intertwines_jordan_iff_chainBasis (B.map Complex.ofRealHom)
    P.val d μ e).mp ⟨P.isUnit, hP⟩
  exact ⟨d, b, fun _ => rfl, h₀, hs⟩
