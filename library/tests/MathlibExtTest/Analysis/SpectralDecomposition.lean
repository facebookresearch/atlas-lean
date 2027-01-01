/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpectralDecomposition
import Mathlib.Tactic.FinCases

/-!
# Spectral decomposition at a defective zero eigenvalue

For a single nilpotent Jordan block, the nilpotent summand is the whole matrix, not the
projector. Check its two projector products and the power formula at exponent two.
-/

namespace MathlibExtTest.Analysis.SpectralDecomposition

open MathlibExt.LinearAlgebra.SpectralProjectors
open scoped Classical

private def N : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

example :
    let ι := N.charpoly.roots.toFinset
    let f : Module.End ℂ (Fin 2 → ℂ) := Matrix.toLinAlgEquiv' N
    ∃ h : DirectSum.IsInternal (fun i : ι ↦ f.maxGenEigenspace (i : ℂ)),
      ∃ i : ι,
        let P := Matrix.toLinAlgEquiv'.symm (projector f (fun j : ι ↦ (j : ℂ)) h i)
        P * N = N ∧ N * P = N ∧ P * N ^ 2 = 0 := by
  have hu : N.IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [N]
  have hroots : N.charpoly.roots = {0, 0} := by
    rw [Matrix.charpoly_of_isUpperTriangular N hu]
    simp [N, Fin.prod_univ_succ, Polynomial.roots_mul]
  let ι := N.charpoly.roots.toFinset
  let i : ι := ⟨0, by simp [ι, hroots]⟩
  have he (j : ι) : j = i := by
    apply Subtype.ext
    have hj : (j : ℂ) ∈ N.charpoly.roots.toFinset := j.property
    rw [hroots] at hj
    change (j : ℂ) = 0
    simpa using hj
  obtain ⟨h, _, hsum, hmul, _, hpow⟩ :=
    MathlibExt.Analysis.SpectralProjectors.spectral_decomposition N
  refine ⟨h, i, ?_⟩
  let P := Matrix.toLinAlgEquiv'.symm
    (projector (Matrix.toLinAlgEquiv' N) (fun j : ι ↦ (j : ℂ)) h i)
  have hD : N = (N - (i : ℂ) • 1) * P := by
    rw [Finset.sum_eq_single i (fun j _ hji ↦ (hji (he j)).elim) (by simp)] at hsum
    simpa only [i, zero_smul, zero_add] using hsum
  have hN : N ^ 2 = 0 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [N, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  have hdiag := hmul i i
  dsimp only at hdiag
  rw [ite_eq_left rfl, ← hD] at hdiag
  refine ⟨hdiag.1.trans hdiag.2, hdiag.2, ?_⟩
  have hp := (hpow i 2).2
  dsimp only at hp
  rw [← hD] at hp
  exact hp.trans (by rw [show (i : ℂ) = 0 from rfl, zero_smul, zero_add, hN, zero_mul])

end MathlibExtTest.Analysis.SpectralDecomposition
