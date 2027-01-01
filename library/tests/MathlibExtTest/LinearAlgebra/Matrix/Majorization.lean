/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.Matrix.Majorization

open Matrix MathlibExt.LinearAlgebra.Matrix.MajorizationWanted

-- The permutation mixture still has total mass one when the spectrum is empty.
example {H K : Matrix (Fin 0) (Fin 0) ℝ} (hH : H.IsHermitian) (hK : K.IsHermitian) :
    ∃ (k : ℕ) (p : Fin k → ℝ) (U : Fin k → Matrix (Fin 0) (Fin 0) ℝ),
      (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧ (∀ j, U j ∈ unitaryGroup (Fin 0) ℝ) ∧
        H = ∑ j, p j • (U j * K * (U j)ᴴ) := by
  apply (majorize_iff_exists_sum_smul_unitary_conj hH hK).mp
  refine ⟨by simp, fun s ↦ ⟨s, rfl, ?_⟩⟩
  rw [Subsingleton.elim s ∅]
  simp

-- A single complex unitary conjugation gives every subset bound.
example {n : Type*} [Fintype n] [DecidableEq n] {H K : Matrix n n ℂ}
    (hH : H.IsHermitian) (hK : K.IsHermitian) (U : Matrix n n ℂ)
    (hU : U ∈ unitaryGroup n ℂ) (h : H = U * K * Uᴴ) (s : Finset n) :
    ∃ t : Finset n, t.card = s.card ∧ ∑ i ∈ s, hH.eigenvalues i ≤ ∑ i ∈ t, hK.eigenvalues i := by
  refine ((majorize_iff_exists_sum_smul_unitary_conj hH hK).mpr
    ⟨1, fun _ ↦ 1, fun _ ↦ U, fun _ ↦ zero_le_one, by simp, fun _ ↦ hU, ?_⟩).2 s
  simpa using h
