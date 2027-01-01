/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.FieldTheory.Differential.SeparableAdjoin

open Differential IntermediateField Polynomial

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [Differential K]

-- The generator can already lie in the base field.
example (a : K) :
    ∃! _D : Differential K⟮algebraMap K L a⟯, DifferentialAlgebra K K⟮algebraMap K L a⟯ :=
  (existsUnique_adjoinSimple_of_isSeparable (isSeparable_algebraMap (K := L) a)).2.1

-- Specializing the formula to X determines the derivative of the generator.
example {α : L} (hα : IsSeparable K α) :
    let x := AdjoinSimple.gen K α
    let m := minpoly K α
    ∃ _D : Differential K⟮α⟯, DifferentialAlgebra K K⟮α⟯ ∧
      x′ = -(aeval x (mapCoeffs m) / aeval x (derivative m)) := by
  obtain ⟨_, ⟨D, hD, _⟩, formula⟩ := existsUnique_adjoinSimple_of_isSeparable hα
  refine ⟨D, hD, ?_⟩
  simpa using formula (X : K[X])
