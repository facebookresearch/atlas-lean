/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Analytic.AugmentedTaylorEvaluation
public import MathlibExt.RingTheory.MvPowerSeries.NilpotentYoneda

/-!
# Analytic Taylor evaluation as nilpotent evaluation of the Taylor series

Let `𝕜` be a complete nontrivially normed field of characteristic zero, `σ` a finite type,
`ε : A →ₐ[𝕜] 𝕜` an algebra map with `RingHom.ker ε ^ (k + 1) = ⊥` and `w : σ → A`. The analytic
Taylor evaluation `ε.analyticTaylorEval hε w f` is the evaluation
`MvPowerSeries.nilpotentEvalAlgHom` of the Taylor series `mvTaylorSeries f (fun i ↦ ε (w i))` at the
displacements `w i - algebraMap 𝕜 A (ε (w i))`, which lie in the nilpotent ideal `RingHom.ker ε`.
-/

@[expose] public section

namespace AlgHom

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]
  {σ : Type*} [Fintype σ] {A : Type*} [CommRing A] [Algebra 𝕜 A]

/-- Analytic Taylor evaluation is nilpotent evaluation of the Taylor series: for
`ε : A →ₐ[𝕜] 𝕜` with `RingHom.ker ε ^ (k + 1) = ⊥`, `w : σ → A` and `f` analytic at
`x = fun i ↦ ε (w i)`, `ε.analyticTaylorEval hε w f` is
`MvPowerSeries.nilpotentEvalAlgHom (RingHom.ker ε) _ (fun i ↦ w i - algebraMap 𝕜 A (x i)) _`
applied to `mvTaylorSeries f x`. -/
theorem analyticTaylorEval_eq_nilpotentEvalAlgHom (ε : A →ₐ[𝕜] 𝕜) {k : ℕ}
    (hε : RingHom.ker ε ^ (k + 1) = ⊥) (w : σ → A)
    (f : analyticAtSubalgebra 𝕜 (σ → 𝕜) 𝕜 (fun i ↦ ε (w i))) :
    ε.analyticTaylorEval hε w f =
      MvPowerSeries.nilpotentEvalAlgHom (RingHom.ker ε) ⟨k + 1, hε⟩
        (fun i ↦ w i - algebraMap 𝕜 A (ε (w i))) (fun i ↦ by simp)
        (mvTaylorSeries f fun i ↦ ε (w i)) := by
  refine Eq.trans ?_ (congrFun (MvPowerSeries.coe_nilpotentEvalAlgHom (R := 𝕜) (RingHom.ker ε)
    ⟨k + 1, hε⟩ (fun i ↦ w i - algebraMap 𝕜 A (ε (w i))) fun i ↦ by simp)
      (mvTaylorSeries f fun i ↦ ε (w i))).symm
  refine (analyticTaylorEval_apply ε hε w f).trans
    (MvPowerSeries.nilpotentEval_eq_aeval_of_forall_coeff (RingHom.ker ε) ⟨k + 1, hε⟩ hε
      (fun i ↦ by simp) _ _ fun d hd ↦ ?_).symm
  rw [← truncTotal_mvTaylorSeries, MvPowerSeries.coeff_truncTotal _ hd]

end AlgHom
