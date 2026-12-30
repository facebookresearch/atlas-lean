/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.EllSpace
import Mathlib.Topology.Instances.Nat

open EllSpace

example {X : Type*} [TopologicalSpace X] (h : isEll X) (f : LocallyConstant X ℂ)
    (hf : HasCompactSupport (f : X → ℂ)) : f ∈ tests X :=
  ((description h).1 f).mpr hf

example : (1 : LocallyConstant (Fin 2) ℂ) ∈ tests (Fin 2) :=
  (description (X := Fin 2) ⟨inferInstance, inferInstance⟩).2.1.mpr inferInstance

-- On the infinite discrete space there are point idempotents but no global identity.
example (n : ℕ) :
    (∃ f ∈ tests ℕ, f n = 1 ∧ f * f = f ∧ Function.support (f : ℕ → ℂ) ⊆ {n}) ∧
    ¬ ∃ e ∈ tests ℕ, ∀ f ∈ tests ℕ, e * f = f := by
  have h : isEll ℕ := by
    refine ⟨inferInstance, PrespectralSpace.of_isTopologicalBasis
      (isTopologicalBasis_singletons ℕ) ?_⟩
    rintro _ ⟨x, rfl⟩
    exact isCompact_singleton
  refine ⟨bump h n {n} ((isOpen_discrete _).mem_nhds rfl), ?_⟩
  rw [(description h).2.2]
  exact not_compactSpace_iff.mpr inferInstance
