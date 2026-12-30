/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.LogPairDiscrepancyModelCalculus

/-!
# Tests for the model calculus of a log pair

Over a field of characteristic zero, the first test takes a proper birational morphism from a
normal variety of the same dimension as the log pair. It checks that the model's canonical form
is the nonzero pullback of the pair's form and that its divisor has finite support. The second
test checks that the identity model of a dimension-zero log pair induces the identity field map.
-/

noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.LogPairDiscrepancyModelCalculus

open _root_.AlgebraicGeometry CategoryTheory
open MathlibExt.AlgebraicGeometry.BirationalResolution MathlibExt.AlgebraicGeometry.LogPairs
open WantedExt.AlgebraicGeometry.LogPairDiscrepancyWanted

universe u

variable {k : Type u} [Field k] [CharZero k] {n : ℕ}

attribute [local instance] fractionAlgebra

-- Extract a nonzero pullback with finite divisor without supplying a model calculus instance.
example (P : LogPair k n) (W : NormalVariety k n) (f : W.X ⟶ P.variety.X)
    [IsProper f.left] (hf : IsBirationalMorphism f.left) :
    ∃ (e : FunctionField P.variety ≃ₐ[k] FunctionField W) (C : CanonicalData W),
      let η := rationalTopMap e.toAlgHom P.canonical.form
      C.form = η ∧ η ≠ 0 ∧ (Function.support (canonicalCoefficient W η C.frames)).Finite := by
  obtain ⟨D⟩ := (model_calculus k n P).data W f hf
  exact ⟨D.fieldIso, D.canonical, D.formNormalized, D.formNormalized ▸ D.canonical.nonzero,
    D.formNormalized ▸ D.canonical.finite⟩

-- The identity model induces the identity on the function field, even in dimension zero.
example (P : LogPair k 0) : ∃ D : BirationalData P P.variety (𝟙 P.variety.X),
    D.fieldIso = AlgEquiv.refl := by
  obtain ⟨D⟩ := (model_calculus k 0 P).data P.variety (𝟙 P.variety.X)
    (Scheme.BirationalOver.refl (𝟙 P.variety.X.left))
  refine ⟨D, ?_⟩
  ext a
  change D.fieldIso.toRingHom a = a
  rw [D.fieldNormalized]
  simp [genericMap]
  rfl

end MathlibExtTest.AlgebraicGeometry.LogPairDiscrepancyModelCalculus
