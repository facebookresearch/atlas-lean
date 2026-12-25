/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.FieldEtaleSplitting

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.IntegralUnramifiedCyclePairing
open MathlibExt.AlgebraicGeometry.SmallEtaleGeometricTrace

variable (k L Ω : Type) [Field k] [Field L] [Field Ω] [Algebra k L]
  [Module.Finite k L] [Algebra k Ω] [IsAlgClosed Ω]

example : ∃ F : IntermediateField k Ω, Module.Finite k F ∧ Algebra.IsSeparable k F ∧
    ∀ (B : Type) [Field B] [IsAlgClosed B] (u : Spec (.of B) ⟶ Spec (.of F)),
      Nonempty (Lifts (Spec.algebraMap k L) (Spec.algebraMap k Ω) ≃
        Lifts (Spec.algebraMap k L) (u ≫ Spec.algebraMap k F)) := by
  obtain ⟨F, hf, hs, h⟩ := splittingSubfield k L Ω
  choose b ht hb using h F le_rfl
  refine ⟨F, hf, hs, ?_⟩
  intro B _ _ u
  obtain ⟨e, _⟩ := relabelFieldLifts (Spec.algebraMap F Ω) b ht hb _ u rfl
  exact ⟨e⟩
