/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SignedSumGram

open Finset MathlibExt.Analysis.InnerProductSpace.RademacherTypeCotype
open InnerProductSpace

namespace MathlibExtTest.LinearAlgebra.Matrix.SignedSumGram

-- Recover an actual signing as in Axler's exercise, not only a bound on an infimum.
example {K E : Type*} [RCLike K] [NormedAddCommGroup E] [InnerProductSpace K E]
    {m : ℕ} (v : Fin m → E) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ∃ ε : Fin m → Bool, ‖∑ i, rademacherSign K ε i • v i‖ ≤ Real.sqrt m := by
  let f (ε : Fin m → Bool) := ‖∑ i, rademacherSign K ε i • v i‖
  obtain ⟨ε, _, hε⟩ := univ.exists_min_image f univ_nonempty
  exact ⟨ε, (le_ciInf fun δ ↦ hε δ (mem_univ δ)).trans
    (min_signedSum_norm_le_and_eq_iff (K := K) v hv).1⟩

-- The two unit vectors 1 and i in the complex line attain equality although their complex
-- inner product is nonzero. Ordinary complex orthogonality would give a false criterion.
example : (⨅ ε : Fin 2 → Bool, ‖∑ i, rademacherSign ℂ ε i • (![1, Complex.I] : Fin 2 → ℂ) i‖) =
    Real.sqrt 2 ∧ inner ℂ (1 : ℂ) Complex.I ≠ 0 := by
  let v : Fin 2 → ℂ := ![1, Complex.I]
  have hu (i) : ‖v i‖ = 1 := by fin_cases i <;> simp [v]
  have h := min_signedSum_norm_le_and_eq_iff (K := ℂ) v (fun i ↦ (hu i).le)
  refine ⟨?_, by simp [RCLike.inner_apply]⟩
  apply h.2.mpr ⟨hu, ?_⟩
  intro i j hne
  fin_cases i <;> fin_cases j <;> simp_all [v, RCLike.inner_apply]

-- Two copies of the same real unit vector fail to attain equality.
example : (⨅ ε : Fin 2 → Bool, ‖∑ i, rademacherSign ℝ ε i • (1 : ℝ)‖) < Real.sqrt 2 := by
  have h := min_signedSum_norm_le_and_eq_iff (K := ℝ) (fun _ : Fin 2 ↦ (1 : ℝ)) (by simp)
  refine lt_of_le_of_ne h.1 fun heq ↦ ?_
  have ho := (h.2.mp heq).2 (i := 0) (j := 1) (by decide)
  simp at ho

end MathlibExtTest.LinearAlgebra.Matrix.SignedSumGram
