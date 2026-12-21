/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.CliffordAlgebra.VolumeElement
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the square and parity of a Clifford volume element -/

open CliffordAlgebra

namespace VolumeElementTest

private noncomputable abbrev b := Pi.basisFun ℚ (Fin 2)
private abbrev Q : QuadraticForm ℚ (Fin 2 → ℚ) :=
  QuadraticMap.weightedSumSquares ℚ (![2, -3] : Fin 2 → ℚ)

private noncomputable instance : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)

private lemma ortho : Pairwise fun i j => Q.IsOrtho (b i) (b j) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    norm_num [b, Q, QuadraticMap.isOrtho_def, Fin.sum_univ_two, Pi.single_apply] at *

-- The minus from swapping two factors cancels the negative Gram determinant.
example : (ι Q (b 0) * ι Q (b 1)) ^ 2 = algebraMap ℚ _ 6 := by
  have hd : Q.toMatrix b = Matrix.diagonal (![2, -3] : Fin 2 → ℚ) := by
    ext i j
    rw [QuadraticForm.toMatrix, LinearMap.toMatrix₂_apply]
    by_cases h : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq, Q.associated_eq_self_apply ℚ]
      fin_cases i <;> norm_num [Q, b, Fin.sum_univ_two, Pi.single_apply]
    · simpa [Matrix.diagonal_apply, h] using (QuadraticMap.associated_isOrtho.mpr (ortho h))
  have hval : (-1 : ℚ) ^ Nat.choose 2 2 * Q.discr b = 6 := by
    norm_num [QuadraticForm.discr, hd, Fin.prod_univ_two, Matrix.det_diagonal, Nat.choose]
  have h := volumeElement_sq_eq_signed_discr Q b ortho
  rw [hval] at h
  simpa [List.ofFn_succ] using h

-- In even rank the top word anticommutes with an embedded vector.
example (v : Fin 2 → ℚ) : (ι Q (b 0) * ι Q (b 1)) * ι Q v =
    -(ι Q v * (ι Q (b 0) * ι Q (b 1))) := by
  simpa [List.ofFn_succ] using volumeElement_mul_eq_of_parity Q b ortho (ι Q v)

-- In odd rank, even a totally degenerate form gives a central top word: no inverse is needed.
example {V : Type*} [AddCommGroup V] [Module ℚ V] (c : Module.Basis (Fin 3) ℚ V)
    (a : CliffordAlgebra (0 : QuadraticForm ℚ V)) :
    Commute (List.ofFn fun i => ι (0 : QuadraticForm ℚ V) (c i)).prod a := by
  have h := volumeElement_mul_eq_of_parity (n := 2) (0 : QuadraticForm ℚ V) c
    (fun _ _ _ => QuadraticMap.IsOrtho.all _ _) a
  simpa [Commute, SemiconjBy, show Even 2 from ⟨1, rfl⟩] using h

-- Changing the coordinate basis changes the square by the square of the transition determinant.
example {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℚ V] (q : QuadraticForm ℚ V)
    (e f : Module.Basis (Fin n) ℚ V) (he : Pairwise fun i j => q.IsOrtho (e i) (e j))
    (hf : Pairwise fun i j => q.IsOrtho (f i) (f j)) :
    (List.ofFn fun i => ι q (e i)).prod ^ 2 =
      (LinearMap.id.toMatrix e f).det ^ 2 • (List.ofFn fun i => ι q (f i)).prod ^ 2 := by
  rw [volumeElement_sq_eq_signed_discr q e he, volumeElement_sq_eq_signed_discr q f hf,
    Algebra.smul_def, ← map_mul]
  congr 1
  have hd : q.discr e = (LinearMap.id.toMatrix e f).det * (LinearMap.id.toMatrix e f).det *
      q.discr f := by
    have hcomp : q.comp (LinearMap.id : V →ₗ[ℚ] V) = q := by ext; rfl
    simpa only [hcomp] using QuadraticForm.discr_comp (b := e) f q LinearMap.id
  rw [hd]; ring

end VolumeElementTest
