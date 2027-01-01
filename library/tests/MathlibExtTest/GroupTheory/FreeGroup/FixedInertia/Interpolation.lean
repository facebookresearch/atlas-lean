/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroup.FixedInertia.Interpolation

namespace FreeGroup.FixedInertia.Tests

-- On the inverse square the trivial character gives full rank, while the sign character
-- gives full rank after twisting by itself. A single character achieves both bounds.
example :
    let τ : Representation ℝ (FreeGroup Unit) ℝ :=
      (Units.coeHom _).comp (FreeGroup.lift fun _ : Unit => (-1 : (Module.End ℝ ℝ)ˣ))
    let w := fun _ : Unit => (FreeGroup.of () * FreeGroup.of ())⁻¹
    ∃ η : Representation ℝ (FreeGroup Unit) ℝ,
      defect η w = 0 ∧ defect (η.tprod τ) w = 0 := by
  intro τ w
  let g := FreeGroup.of ()
  let a := FreeGroupBasis.ofFreeGroup Unit
  have full {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (π : Representation ℝ (FreeGroup Unit) V) (hπ : π g = LinearMap.id) :
      defect π w = 0 := by
    have hv : values π w = ⊤ := by
      apply top_unique
      intro v _
      obtain ⟨d, hd, hz⟩ := exists_crossed a π (fun _ => (2 : ℝ)⁻¹ • -v ())
      have h0 : d 1 = 0 := by simpa using hd 1 1
      have hg : d g = (2 : ℝ)⁻¹ • -v () := hz ()
      have hs : d (g * g) = -v () := by
        rw [hd, hπ, LinearMap.id_apply, hg, ← two_smul ℝ, smul_inv_smul₀ two_ne_zero]
      refine ⟨d, hd, fun i => ?_⟩
      have he := hd (g * g) (g * g)⁻¹
      rw [mul_inv_cancel, h0, hs, _root_.map_mul, hπ] at he
      exact (neg_add_eq_zero.mp he.symm).symm
    rw [defect, hv]
    simp
  have ht : τ g = -LinearMap.id := rfl
  have hτ : (τ.tprod τ) g = LinearMap.id := by
    apply TensorProduct.ext'
    intro x y
    simp [Representation.tprod_apply, ht, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  obtain ⟨η, h, h'⟩ := interpolate_defect a w (Representation.trivial ℝ _ ℝ) τ τ
  rw [full (Representation.trivial ℝ _ ℝ) rfl] at h
  rw [full _ hτ] at h'
  exact ⟨η, Nat.eq_zero_of_le_zero h, Nat.eq_zero_of_le_zero h'⟩

-- The family and the free basis may both be empty.
example (ρ σ τ : Representation ℝ (FreeGroup Empty) ℝ) :
    ∃ η : Representation ℝ (FreeGroup Empty) ℝ,
      defect η FreeGroup.of ≤ defect ρ FreeGroup.of ∧
        defect (η.tprod τ) FreeGroup.of ≤ defect (σ.tprod τ) FreeGroup.of :=
  interpolate_defect (FreeGroupBasis.ofFreeGroup Empty) FreeGroup.of ρ σ τ

end FreeGroup.FixedInertia.Tests
