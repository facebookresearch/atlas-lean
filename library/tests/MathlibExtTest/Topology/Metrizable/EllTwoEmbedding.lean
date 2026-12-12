/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Metrizable.EllTwoEmbedding

open Topology TopologicalSpace Set
open scoped lp

-- On compact spaces the embedding has closed image in the norm topology.
example (X : Type*) [TopologicalSpace X] [T2Space X] [CompactSpace X] [SecondCountableTopology X] :
    ∃ f : X → ℓ²(ℕ, ℝ), IsClosedEmbedding f := by
  obtain ⟨f, hf⟩ := exists_isEmbedding_ellTwo X
  exact ⟨f, hf.continuous.isClosedEmbedding hf.injective⟩

-- Baire space is not compact. Its topology, not just its underlying set, is recovered from ℓ².
example : ∃ f : (ℕ → ℕ) → ℓ²(ℕ, ℝ), Function.Injective f ∧ ∀ U : Set (ℕ → ℕ),
    IsOpen U ↔ ∃ V : Set ℓ²(ℕ, ℝ), IsOpen V ∧ f ⁻¹' V = U := by
  obtain ⟨f, hf⟩ := exists_isEmbedding_ellTwo (ℕ → ℕ)
  exact ⟨f, hf.injective, fun _ ↦ hf.isInducing.isOpen_iff⟩
