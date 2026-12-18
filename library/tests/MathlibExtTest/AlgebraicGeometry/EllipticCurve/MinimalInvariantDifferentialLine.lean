/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.MinimalInvariantDifferentialLine

/-! Tests for `MathlibExt.AlgebraicGeometry.EllipticCurve.MinimalInvariantDifferentialLine`. -/

namespace MinimalInvariantDifferentialLineTest

open WeierstrassCurve

#check @span_invariantDifferential_variableChange_of_isMinimal

variable (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type} [Field K]
  [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) [W.IsElliptic]
  (C : VariableChange K) [IsMinimal R W] [IsMinimal R (C • W)]

/-- The invariant differential of `C • W` is the image of an `R`-multiple of that of `W`. -/
example : ∃ r : R, kaehlerMapAlgHom (W.variableChangeEquiv C).toAlgHom
    (r • W.invariantDifferential W.isUnit_Δ.ne_zero) =
      (C • W).invariantDifferential (C • W).isUnit_Δ.ne_zero := by
  have h := Submodule.mem_span_singleton_self (R := R)
    ((C • W).invariantDifferential (C • W).isUnit_Δ.ne_zero)
  rw [span_invariantDifferential_variableChange_of_isMinimal R W C, Submodule.mem_map] at h
  obtain ⟨x, hx, hxω⟩ := h
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
  exact ⟨r, hxω⟩

end MinimalInvariantDifferentialLineTest
