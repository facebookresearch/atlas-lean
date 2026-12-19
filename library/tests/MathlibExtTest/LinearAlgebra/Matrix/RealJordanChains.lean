/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.RealJordanChains
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix Module Finset

-- A length-two chain at 2-i, not an eigenbasis: the second complex vector feeds the first.
private abbrev A : Matrix (Fin 4) (Fin 4) ℝ :=
  !![2, 1, 1, 0; -1, 2, 0, 1; 0, 0, 2, 1; 0, 0, -1, 2]
private abbrev d (_ : Fin 1) := 1
private abbrev J := Σ i : Fin 1, Fin (d i + 1)
private def u (t : J) : Fin 4 → ℂ :=
  if t.2 = 0 then ![Complex.I, 1, 0, 0] else ![0, 0, Complex.I, 1]
private abbrev g (t : J) (j : Fin 4) := (u t j).im
private abbrev h (t : J) (j : Fin 4) := (u t j).re

private lemma hu : LinearIndependent ℂ u := by
  apply Fintype.linearIndependent_iff.mpr; intro c hc
  have coeff (j : Fin 4) := congrFun hc j
  simp only [Fintype.sum_sigma, Fintype.sum_unique, Pi.zero_apply] at coeff
  change ∀ j : Fin 4, (∑ t : Fin 2, c ⟨0, t⟩ • u ⟨0, t⟩) j = 0 at coeff
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at coeff
  rintro ⟨i, j⟩; fin_cases i; fin_cases j
  · simpa [u] using coeff 1
  · simpa [u] using coeff 3

private lemma start (i : Fin 1) : (A.map Complex.ofRealHom).mulVecLin (u ⟨i, 0⟩) =
    ((2 : ℂ) + (-1 : ℂ) * Complex.I) • u ⟨i, 0⟩ := by
  funext k; fin_cases k <;>
    norm_num [A, u, mulVec, dotProduct, Fin.sum_univ_succ, Complex.I_sq] <;> ring_nf
  simp [add_comm]

private lemma step (i : Fin 1) (j : Fin (d i)) :
    (A.map Complex.ofRealHom).mulVecLin (u ⟨i, j.succ⟩) =
      ((2 : ℂ) + (-1 : ℂ) * Complex.I) • u ⟨i, j.succ⟩ + u ⟨i, j.castSucc⟩ := by
  fin_cases j; funext k; fin_cases k <;>
    norm_num [A, u, mulVec, dotProduct, Fin.sum_univ_succ, Complex.I_sq] <;> ring_nf
  simp [add_comm]

-- The four real vectors are jointly independent. The two top-vector recurrences have
-- opposite off-diagonal signs and both retain their respective predecessors.
example : LinearIndependent ℝ (Sum.elim g h) ∧
    A.mulVecLin (g ⟨0, 1⟩) = (2 : ℝ) • g ⟨0, 1⟩ - h ⟨0, 1⟩ + g ⟨0, 0⟩ ∧
    A.mulVecLin (h ⟨0, 1⟩) = g ⟨0, 1⟩ + (2 : ℝ) • h ⟨0, 1⟩ + h ⟨0, 0⟩ := by
  have H := A.realify_jordan_chains 2 (-1) (by norm_num) d u hu
    (by simpa only [Complex.ofReal_ofNat, Complex.ofReal_neg, Complex.ofReal_one] using start)
    (by simpa only [Complex.ofReal_ofNat, Complex.ofReal_neg, Complex.ofReal_one] using step)
  refine ⟨H.1, ?_⟩
  simpa only [neg_one_smul, neg_neg, one_smul, sub_eq_add_neg] using! H.2.2.2 0 0

-- The complexified real span contains the conjugate top vector, not just the original chain.
example : (![(0 : ℂ), 0, -Complex.I, 1] : Fin 4 → ℂ) ∈
    Submodule.span ℂ (Set.range (Sum.elim (fun t k => (g t k : ℂ)) (fun t k => (h t k : ℂ)))) := by
  have H := A.realify_jordan_chains 2 (-1) (by norm_num) d u hu
    (by simpa only [Complex.ofReal_ofNat, Complex.ofReal_neg, Complex.ofReal_one] using start)
    (by simpa only [Complex.ofReal_ofNat, Complex.ofReal_neg, Complex.ofReal_one] using step)
  rw [show Submodule.span ℂ (Set.range (Sum.elim (fun t k => (g t k : ℂ))
    (fun t k => (h t k : ℂ)))) = _ from H.2.1]
  apply Submodule.mem_sup_right; apply Submodule.subset_span
  refine ⟨⟨0, 1⟩, ?_⟩; funext k; fin_cases k <;> simp [u]
