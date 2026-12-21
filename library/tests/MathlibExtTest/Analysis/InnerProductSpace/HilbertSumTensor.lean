/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.HilbertSumTensor

/-!
# Tests for the Hilbert tensor product of a countable Hilbert sum

* The identification exists for the Hilbert sum of copies of `ℂ` tensored with `ℂ`.
* The unitary keeps the norm `‖x‖ * ‖y‖` of a pure tensor.
* Two unitaries with the pure-tensor formula are equal.
-/

namespace MathlibExtTest.Analysis.InnerProductSpace.HilbertSumTensor

open UniformSpace TopologicalSpace MathlibExt.Analysis.InnerProductSpace.HilbertSumTensor
open scoped TensorProduct

/-- The identification exists for the Hilbert sum of copies of `ℂ` tensored with `ℂ`. -/
example : ∃ U : Completion (lp (fun _ : ℕ+ => ℂ) 2 ⊗[ℂ] ℂ) ≃ₗᵢ[ℂ]
      lp (fun _ : ℕ+ => Completion (ℂ ⊗[ℂ] ℂ)) 2,
    ∀ (x : lp (fun _ : ℕ+ => ℂ) 2) (y : ℂ) (j : ℕ+),
      U ((x ⊗ₜ[ℂ] y : lp (fun _ : ℕ+ => ℂ) 2 ⊗[ℂ] ℂ) : Completion _) j =
        ((x j ⊗ₜ[ℂ] y : ℂ ⊗[ℂ] ℂ) : Completion (ℂ ⊗[ℂ] ℂ)) :=
  (hilbertSum_tensor_unitary (H := fun _ => ℂ) (K := ℂ)).exists

variable {H : ℕ+ → Type*} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℂ (H j)]
  [∀ j, CompleteSpace (H j)] [∀ j, SeparableSpace (H j)] {K : Type*} [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] [CompleteSpace K] [SeparableSpace K]

/-- The unitary keeps the norm `‖x‖ * ‖y‖` of a pure tensor. -/
example (x : lp H 2) (y : K) : ∃ U : Completion (lp H 2 ⊗[ℂ] K) ≃ₗᵢ[ℂ]
      lp (fun j => Completion (H j ⊗[ℂ] K)) 2,
    ‖U ((x ⊗ₜ[ℂ] y : lp H 2 ⊗[ℂ] K) : Completion (lp H 2 ⊗[ℂ] K))‖ = ‖x‖ * ‖y‖ := by
  obtain ⟨U, -, -⟩ := hilbertSum_tensor_unitary (H := H) (K := K)
  exact ⟨U, by rw [LinearIsometryEquiv.norm_map, Completion.norm_coe, TensorProduct.norm_tmul]⟩

/-- Two unitaries with the pure-tensor formula are equal. -/
example (U U' : Completion (lp H 2 ⊗[ℂ] K) ≃ₗᵢ[ℂ] lp (fun j => Completion (H j ⊗[ℂ] K)) 2)
    (hU : ∀ (x : lp H 2) (y : K) (j : ℕ+),
      U ((x ⊗ₜ[ℂ] y : lp H 2 ⊗[ℂ] K) : Completion (lp H 2 ⊗[ℂ] K)) j =
        ((x j ⊗ₜ[ℂ] y : H j ⊗[ℂ] K) : Completion (H j ⊗[ℂ] K)))
    (hU' : ∀ (x : lp H 2) (y : K) (j : ℕ+),
      U' ((x ⊗ₜ[ℂ] y : lp H 2 ⊗[ℂ] K) : Completion (lp H 2 ⊗[ℂ] K)) j =
        ((x j ⊗ₜ[ℂ] y : H j ⊗[ℂ] K) : Completion (H j ⊗[ℂ] K))) :
    U = U' :=
  (hilbertSum_tensor_unitary (H := H) (K := K)).unique hU hU'

end MathlibExtTest.Analysis.InnerProductSpace.HilbertSumTensor
