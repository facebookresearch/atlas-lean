/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.NonDiagonalizablePureStateAIMFunctionalAnalysisProblem33

/-!
# Detecting a non-diagonalizable pure state with norm-one operators
-/

namespace MathlibExtTest.Analysis.NonDiagonalizablePureStateAIMFunctionalAnalysisProblem33

open MathlibExt.Analysis.NonDiagonalizablePureStateAIMFunctionalAnalysisProblem33Wanted
open MathlibExt.Analysis.KadisonSingerPureStateExtensionOWR4807Problem001Wanted (Ell2)

open Filter

example : ∃ φ : (Ell2 →L[ℂ] Ell2) →ₗ[ℂ] ℂ, IsPureState φ ∧
    ∀ (e : HilbertBasis ℕ ℂ Ell2) (U : Ultrafilter ℕ), ∃ T : Ell2 →L[ℂ] Ell2,
      ‖T‖ = 1 ∧ ¬ Tendsto (fun k => inner ℂ (e k) (T (e k))) (U : Filter ℕ) (nhds (φ T)) := by
  obtain ⟨φ, hφ⟩ := not_forall.mp everyPureStateDiagonalizable_refuted
  obtain ⟨hp, hd⟩ := not_imp.mp hφ
  refine ⟨φ, hp, fun e U => ?_⟩
  by_contra! h
  apply hd
  refine ⟨e, U, fun T => ?_⟩
  by_cases hz : T = 0
  · simp [hz]
  let c : ℂ := (‖T‖ : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hu : ‖c⁻¹ • T‖ = 1 := by simp [norm_smul, c, norm_ne_zero_iff.mpr hz]
  have hlim := (h (c⁻¹ • T) hu).const_mul c
  simpa [inner_smul_right, smul_eq_mul, ← mul_assoc, hc] using hlim

end MathlibExtTest.Analysis.NonDiagonalizablePureStateAIMFunctionalAnalysisProblem33
