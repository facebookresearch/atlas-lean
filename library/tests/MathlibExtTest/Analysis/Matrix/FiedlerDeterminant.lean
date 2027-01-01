/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.FiedlerDeterminant
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open Matrix Finset
open scoped ComplexOrder

private abbrev Two := Fin (Fintype.card (Fin 2))

private lemma two_sum (f : Two → ℝ) : (∑ i, f i) = f 0 + f 1 := by
  let e := finCongr (Fintype.card_fin 2).symm
  rw [← e.sum_comp f, Fin.sum_univ_two]; rfl

private lemma two_prod (f : Two → ℝ) : (∏ i, f i) = f 0 * f 1 := by
  let e := finCongr (Fintype.card_fin 2).symm
  rw [← e.prod_comp f, Fin.prod_univ_two]; rfl

private lemma two_spec {H : Matrix (Fin 2) (Fin 2) ℂ} (h : H.IsHermitian) {u v : ℝ}
    (hu : v ≤ u) (ht : H.trace.re = u + v) (hd : H.det.re = u * v) :
    h.eigenvalues₀ 0 = u ∧ h.eigenvalues₀ 1 = v := by
  let a := h.eigenvalues₀
  have sum : ∑ i, a i = H.trace.re := by
    change _ = RCLike.re H.trace; rw [h.trace_eq_sum_eigenvalues, map_sum]
    simp only [RCLike.ofReal_re]
    exact ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm.sum_comp a).symm
  have prod : H.det.re = ∏ i, a i := by
    rw [h.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]; change RCLike.re (RCLike.ofReal _ : ℂ) = _
    rw [RCLike.ofReal_re]; exact (Fintype.equivOfCardEq (Fintype.card_fin _)).symm.prod_comp a
  rw [two_sum, ht] at sum; rw [two_prod, hd] at prod
  have e : (a 0 - u) * (a 0 - v) = 0 := by linear_combination a 0 * sum + prod
  have ord : a 1 ≤ a 0 := h.eigenvalues₀_antitone (by decide : (0 : Two) ≤ 1)
  change a 0 = u ∧ a 1 = v
  rcases mul_eq_zero.mp e with h | h <;> constructor <;> linarith

-- The bounds constrain all orientations of two given spectra, with a singular first matrix.
-- Their diagonal realizations have the original characteristic polynomials, not just the
-- prescribed determinants.
example {A B : Matrix (Fin 2) (Fin 2) ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (atrc : A.trace.re = 4) (adet : A.det.re = 0) (btrc : B.trace.re = 4) (bdet : B.det.re = 3) :
    (7 ≤ (A + B).det.re ∧ (A + B).det.re ≤ 15) ∧
      ∃ P L U : Matrix (Fin 2) (Fin 2) ℂ, P.charpoly = A.charpoly ∧ L.charpoly = B.charpoly ∧
        U.charpoly = B.charpoly ∧ (P + L).det.re = 7 ∧ (P + U).det.re = 15 := by
  obtain ⟨a₀, a₁⟩ := two_spec ha.isHermitian (u := 4) (v := 0) (by norm_num)
    (by simpa using atrc) (by simpa using adet)
  obtain ⟨b₀, b₁⟩ := two_spec hb.isHermitian (u := 3) (v := 1) (by norm_num)
    (by rw [btrc]; norm_num) (by simpa using bdet)
  have lo : (∏ i : Two, (ha.isHermitian.eigenvalues₀ i + hb.isHermitian.eigenvalues₀ i)) = 7 := by
    rw [two_prod, a₀, a₁, b₀, b₁]; norm_num
  have hi : (∏ i : Two, (ha.isHermitian.eigenvalues₀ i + hb.isHermitian.eigenvalues₀ i.rev)) =
      15 := by
    rw [two_prod]; change (_ + hb.isHermitian.eigenvalues₀ 1) *
      (_ + hb.isHermitian.eigenvalues₀ 0) = _; rw [a₀, a₁, b₀, b₁]; norm_num
  obtain ⟨P,L,U,_,_,_,_,_,_,p,l,u,x,y⟩ := exists_diagonal_det_add_fiedler_endpoints ha hb
  exact ⟨by simpa only [lo, hi] using det_add_fiedler_bounds ha hb,
    P, L, U, p, l, u, x.trans lo, y.trans hi⟩

-- A genuinely complex orientation with those spectra realizes the interior value 11.
example :
    let A := diagonal (![4, 0] : Fin 2 → ℂ)
    let Z : Matrix (Fin 1) (Fin 2) ℂ := !![1, Complex.I]
    let B := 1 + Zᴴ * Z
    A.PosSemidef ∧ B.PosSemidef ∧ A.trace = 4 ∧ A.det = 0 ∧ B.trace = 4 ∧ B.det = 3 ∧
      (A + B).det = 11 := by
  intro A Z B
  refine ⟨PosSemidef.diagonal (by intro i; fin_cases i <;> norm_num),
    PosSemidef.one.add (posSemidef_conjTranspose_mul_self _), ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [A, B, Z, trace, diag_apply, det_fin_two, Matrix.add_apply, Matrix.mul_apply,
      Matrix.one_apply, conjTranspose_apply, Fin.sum_univ_succ, diagonal_apply, Complex.I_mul_I]
