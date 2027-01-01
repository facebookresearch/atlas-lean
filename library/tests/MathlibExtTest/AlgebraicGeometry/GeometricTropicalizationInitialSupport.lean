/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.GeometricTropicalizationInitialSupport

/-!
# Tests for initial support

Over a complete algebraically closed field with a nontrivial `NNReal`-valued valuation, the
translated initial ideal of a rational torus point is proper exactly at that point's weight.
The second example checks that the unit ideal has empty tropical support in dimension zero.
-/

noncomputable section

open MathlibExt.AlgebraicGeometry.ValuativeTropicalization
open WantedExt.AlgebraicGeometry.GeometricTropicalizationWanted

variable {K : Type} [Field K] [Valued K NNReal] [CompleteSpace K] [IsAlgClosed K]
variable (hv : (Valued.v : Valuation K NNReal).IsNontrivial) {n : ℕ}

example (y t : Fin n → Kˣ) :
    let φ := AddMonoidAlgebra.lift K K (CharacterLattice n)
      ((Units.coeHom K).comp (characterEval y))
    initialIdeal (RingHom.ker φ.toRingHom) t ≠ ⊤ ↔ weightVector t = weightVector y := by
  intro φ
  let I := RingHom.ker φ.toRingHom
  have hy i : φ (characterUnit K n (coordinateExponent i) : CoordinateRing K n) = y i := by
    change φ (AddMonoidAlgebra.single (coordinateExponent i) 1) = _
    simp [φ, characterEval, coordinateExponent, Pi.single_apply]
  have hc (p : Point I K) : coordinates p = y := by
    funext i
    apply Units.ext
    let X : CoordinateRing K n := characterUnit K n (coordinateExponent i)
    have h : X - algebraMap K _ (y i : K) ∈ I := by
      change φ (X - _) = 0
      rw [map_sub, φ.commutes, hy, Algebra.algebraMap_self_apply, sub_self]
    have he : p.hom (X - algebraMap K _ (y i : K)) = 0 := p.annihilates h
    rw [map_sub, p.hom.commutes, Algebra.algebraMap_self_apply, sub_eq_zero] at he
    exact he
  have hr : Set.range (valuationVectorOver (I := I) (L := K)) = {weightVector y} := by
    ext w
    constructor
    · rintro ⟨p, rfl⟩
      change weightVector (coordinates p) = weightVector y
      rw [hc p]
    · rintro (rfl : w = weightVector y)
      let p : Point I K := ⟨φ, le_rfl⟩
      exact ⟨p, congrArg weightVector (hc p)⟩
  rw [initial_support hv, tropicalizationOver, hr, isClosed_singleton.closure_eq]
  rfl

example (t : Fin 0 → Kˣ) :
    weightVector t ∉ tropicalizationOver (L := K) (⊤ : Ideal (CoordinateRing K 0)) := by
  rw [← initial_support hv]
  simp [initialIdeal, Ideal.map_top]
