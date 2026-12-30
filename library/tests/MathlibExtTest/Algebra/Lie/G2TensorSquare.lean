/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Lie.G2TensorSquare

/-!
# The enveloping algebra action on the tensor square
-/

open MathlibExt.GroupTheory.ExceptionalLieTensorSquareWanted.RepresentationTheory
open scoped TensorProduct

example {V : Type} [AddCommGroup V] [Module ℂ V] [LieRingModule (LieAlgebra.g₂ ℂ) V]
    [LieModule ℂ (LieAlgebra.g₂ ℂ) V] (x : LieAlgebra.g₂ ℂ) (v w : V) :
    UniversalEnvelopingAlgebra.ι ℂ x • (v ⊗ₜ[ℂ] w) = ⁅x, v⁆ ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] ⁅x, w⁆ := by
  change UniversalEnvelopingAlgebra.lift ℂ (LieModule.toEnd ℂ (LieAlgebra.g₂ ℂ) (V ⊗[ℂ] V))
    (UniversalEnvelopingAlgebra.ι ℂ x) (v ⊗ₜ[ℂ] w) = _
  rw [UniversalEnvelopingAlgebra.lift_ι_apply, LieModule.toEnd_apply_apply,
    TensorProduct.LieModule.lie_tmul_right]

example : ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
    (_ : LieRingModule (LieAlgebra.g₂ ℂ) V) (_ : LieModule ℂ (LieAlgebra.g₂ ℂ) V),
    Module.finrank ℂ V = 64 ∧ ∃ S : Submodule (UniversalEnvelopingAlgebra ℂ (LieAlgebra.g₂ ℂ))
      (V ⊗[ℂ] V), IsSimpleModule (UniversalEnvelopingAlgebra ℂ (LieAlgebra.g₂ ℂ)) S := by
  obtain ⟨V, a, m, l, h, hd, _, hc⟩ := g2_irrep_tensor_square_decomp
  obtain ⟨_, S, hs, _⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hc]; decide :
    (isotypicComponents (UniversalEnvelopingAlgebra ℂ (LieAlgebra.g₂ ℂ)) (V ⊗[ℂ] V)).ncard ≠ 0)
  exact ⟨V, a, m, l, h, hd, S, hs⟩
