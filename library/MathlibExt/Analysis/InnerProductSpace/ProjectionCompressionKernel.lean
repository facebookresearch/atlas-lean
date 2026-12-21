/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The kernel of the compression of a complementary projection

For orthogonal projections `P` and `I` on a complex inner product space (idempotent and
self-adjoint linear maps), `ker (I (1 - P) I) = ker I ⊔ (range I ⊓ range P)`.

## Main results

* `LinearMap.ker_comp_sub_comp_eq_sup_inf`
-/

@[expose] public section

namespace LinearMap

/-- For idempotent self-adjoint `P`, `I`, the kernel of `I ∘ (1 - P) ∘ I` is
`ker I ⊔ (range I ⊓ range P)`. -/
theorem ker_comp_sub_comp_eq_sup_inf
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (P I : E →ₗ[ℂ] E)
    (hP_idempotent : P.comp P = P)
    (hI_idempotent : I.comp I = I)
    (hP_selfAdjoint : ∀ u v : E, inner ℂ (P u) v = inner ℂ u (P v))
    (hI_selfAdjoint : ∀ u v : E, inner ℂ (I u) v = inner ℂ u (I v)) :
    LinearMap.ker
        (I.comp (((LinearMap.id : E →ₗ[ℂ] E) - P).comp I)) =
      LinearMap.ker I ⊔ (LinearMap.range I ⊓ LinearMap.range P) := by
  have hPP (u : E) : P (P u) = P u := by
    exact LinearMap.congr_fun hP_idempotent u
  have hII (u : E) : I (I u) = I u := by
    exact LinearMap.congr_fun hI_idempotent u
  apply le_antisymm
  · intro x hx
    rw [LinearMap.mem_ker] at hx
    let z : E := ((LinearMap.id : E →ₗ[ℂ] E) - P) (I x)
    have hIz : I z = 0 := by
      simpa [z, LinearMap.comp_apply] using hx
    have hPz : P z = 0 := by
      simp [z, hPP]
    have hzinner : inner ℂ z z = 0 := by
      rw [show z = I x - P (I x) by rfl]
      rw [inner_sub_left]
      rw [hI_selfAdjoint x (I x - P (I x))]
      rw [hP_selfAdjoint (I x) (I x - P (I x))]
      rw [show I (I x - P (I x)) = I z by rfl]
      rw [show P (I x - P (I x)) = P z by rfl]
      simp [hIz, hPz]
    have hz : z = 0 := inner_self_eq_zero.mp hzinner
    have hPI : P (I x) = I x := by
      have : I x - P (I x) = 0 := by simpa [z] using hz
      exact (sub_eq_zero.mp this).symm
    have hker : x - I x ∈ LinearMap.ker I := by
      rw [LinearMap.mem_ker]
      simp [hII]
    have hinter : I x ∈ LinearMap.range I ⊓ LinearMap.range P := by
      rw [Submodule.mem_inf]
      constructor
      · exact ⟨x, rfl⟩
      · exact ⟨I x, hPI⟩
    rw [Submodule.mem_sup]
    exact ⟨x - I x, hker, I x, hinter, by simp⟩
  · apply sup_le
    · intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      simp [LinearMap.comp_apply, hx]
    · intro x hx
      rw [Submodule.mem_inf] at hx
      have hIx : I x = x := by
        rcases hx.1 with ⟨y, rfl⟩
        exact hII y
      have hPx : P x = x := by
        rcases hx.2 with ⟨y, rfl⟩
        exact hPP y
      rw [LinearMap.mem_ker]
      simp [LinearMap.comp_apply, hIx, hPx]

end LinearMap
