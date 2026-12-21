/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Curve.WeilDifferentialDimOne

/-!
# Tests for `WeilDifferentialDimOne`
-/

set_option autoImplicit false

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

-- Some divisor has a nonzero Weil differential.
example [IsCurveOver K F] [Nonempty (Place K F)] [FiniteDimensional K (LSpace (0 : Divisor K F))]
    {γ : ℤ} {D₀ : Divisor K F} (h : RiemannGenusReachedAt γ D₀) :
    ∃ D : Divisor K F, ∃ φ ∈ omegaSpace D, φ ≠ 0 := by
  obtain ⟨φ, hφ, hφ0, -⟩ := exists_weilDifferential_basis_of_genusReached h
  obtain ⟨D, hD⟩ := mem_weilDifferentialModule_iff.mp hφ
  exact ⟨D, φ, hD, hφ0⟩

-- The coefficient of the basis element itself is `1`.
example [IsCurveOver K F] [Nonempty (Place K F)] [FiniteDimensional K (LSpace (0 : Divisor K F))]
    {γ : ℤ} {D₀ : Divisor K F} (h : RiemannGenusReachedAt γ D₀) :
    ∃ φ ∈ weilDifferentialModule K F, φ ≠ 0 ∧ ∀ f : F, φ = weilSmul K F f φ → f = 1 := by
  obtain ⟨φ, hφ, hφ0, -, huniq⟩ := exists_weilDifferential_basis_of_genusReached h
  refine ⟨φ, hφ, hφ0, fun f hf => ?_⟩
  obtain ⟨g, -, hg⟩ := huniq φ hφ
  rw [hg f hf, hg 1 (show φ = weilSmul K F 1 φ by rw [weilSmul_one, LinearMap.id_apply])]

end AlgebraicCurve
