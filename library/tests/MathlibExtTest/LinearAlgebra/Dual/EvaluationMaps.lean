/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Dual.EvaluationMaps

namespace MathlibExtTest.LinearAlgebra.Dual.EvaluationMaps

open Module LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {m : ℕ}

-- Agreement on spanning vectors determines a functional.
example (v : Fin m → V) (hv : Submodule.span K (Set.range v) = ⊤) {f g : Dual K V}
    (h : ∀ i, f (v i) = g (v i)) : f = g :=
  (span_range_eq_top_iff_injective_pi_eval v).mp hv (funext h)

-- Arbitrary values on independent vectors extend to a functional.
example (v : Fin m → V) (hv : LinearIndependent K v) (a : Fin m → K) :
    ∃ f : Dual K V, ∀ i, f (v i) = a i := by
  obtain ⟨f, hf⟩ := (linearIndependent_iff_surjective_pi_eval v).mp hv a
  exact ⟨f, fun i ↦ congrFun hf i⟩

-- Conversely, spanning functionals distinguish vectors.
example (φ : Fin m → Dual K V) (hφ : Submodule.span K (Set.range φ) = ⊤) {x y : V}
    (h : ∀ i, φ i x = φ i y) : x = y :=
  (span_range_eq_top_iff_injective_pi φ).mp hφ (funext h)

-- Two coordinate projections on a three-dimensional space cut out a line.
example : finrank ℚ ↥(⨅ i : Fin 2, ker (proj i.castSucc : (Fin 3 → ℚ) →ₗ[ℚ] ℚ)) = 1 := by
  let φ : Fin 2 → Dual ℚ (Fin 3 → ℚ) := fun i ↦ proj i.castSucc
  have hind : LinearIndependent ℚ φ := by
    apply (linearIndependent_iff_surjective_pi φ).mpr
    intro a
    exact ⟨Fin.snoc a 0, funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ ℚ) 0 a i⟩
  simpa [φ, finrank_fin_fun] using finrank_iInf_ker_of_linearIndependent hind

end MathlibExtTest.LinearAlgebra.Dual.EvaluationMaps
