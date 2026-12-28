/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.PhaseRetrievalRankTwo
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Matrix
open scoped ComplexConjugate

namespace PhaseRetrievalRankTwoTest

private abbrev Two := Matrix (Fin 2) (Fin 2) ℂ
private def family : Fin 4 → Fin 2 → ℂ := ![![1, 0], ![0, 1], ![1, 1], ![1, Complex.I]]

-- The first two probes give the diagonal. The last two distinguish the real and imaginary
-- parts of the off-diagonal. The criterion then recovers every signal up to phase.
example (x y : Fin 2 → ℂ) (h : ∀ i, ‖star (family i) ⬝ᵥ x‖ ^ 2 = ‖star (family i) ⬝ᵥ y‖ ^ 2) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ y = c • x := by
  apply (phase_retrieval_iff_rank_two_kernel family).2 _ x y h
  intro H hH _ hm
  have h0 := hm 0
  have h1 := hm 1
  have h2 := hm 2
  have h3 := hm 3
  simp [family, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply] at h0 h1 h2 h3
  have hs : H 1 0 = conj (H 0 1) := by
    have e := congrArg (fun A : Two ↦ A 1 0) hH.eq
    simpa [conjTranspose_apply, Complex.star_def] using e.symm
  have er := congrArg Complex.re h2
  have ei := congrArg Complex.re h3
  simp [h0, h1, hs] at er ei
  have h01 : H 0 1 = 0 := Complex.ext (by simp; linarith) (by simp; linarith)
  ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1, h01, hs]

-- Keeping just the two coordinate measurements loses relative phase. This invertible
-- Hermitian matrix has rank two and is invisible to both probes.
example : ¬ (∀ x y : Fin 2 → ℂ, (∀ i : Fin 2,
    ‖star (Pi.single i (1 : ℂ)) ⬝ᵥ x‖ ^ 2 = ‖star (Pi.single i (1 : ℂ)) ⬝ᵥ y‖ ^ 2) →
      ∃ c : ℂ, ‖c‖ = 1 ∧ y = c • x) := by
  intro hinj
  let H : Two := !![0, 1; 1, 0]
  have hH : H.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [H]
  have hr : H.rank = 2 := by
    simpa using Matrix.rank_of_det_ne_zero (A := H) (by norm_num [H, det_fin_two])
  have hz := (phase_retrieval_iff_rank_two_kernel (fun i : Fin 2 ↦ Pi.single i (1 : ℂ))).1
    hinj H hH hr.le (by intro i; fin_cases i <;>
      norm_num [H, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.single_apply])
  have he := congrArg (fun A : Two ↦ A 0 1) hz
  norm_num [H] at he

end PhaseRetrievalRankTwoTest
