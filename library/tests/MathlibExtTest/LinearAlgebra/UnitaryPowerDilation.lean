/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.UnitaryPowerDilation
import Mathlib.Analysis.InnerProductSpace.ProdL2

open Module LinearMap WithLp

namespace MathlibExtTest.LinearAlgebra.UnitaryPowerDilation

-- For the zero contraction on the complex line each requested power costs a full new dimension.
-- In particular, even a unitary realizing the first power in two dimensions cannot realize the
-- first two powers there.
example (N : ℕ) (hN : 0 < N) : IsLeast {m : ℕ | ∃ (J : ℂ →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m))
    (U : EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m)),
    (0 : End ℂ ℂ).IsUnitaryPowerDilation N J U} (1 + N) := by
  have h := isLeast_unitaryPowerDilation_dimension (0 : End ℂ ℂ)
    (fun x ↦ by simp) N hN
  have hr : (1 - (0 : End ℂ ℂ).adjoint ∘ₗ (0 : End ℂ ℂ)).range = ⊤ := by
    have he : (1 : End ℂ ℂ) - (0 : End ℂ ℂ).adjoint ∘ₗ 0 = LinearMap.id := by
      apply LinearMap.ext; intro x; simp
    rw [he, range_id]
  rw [hr] at h
  simpa using h

-- Swapping two coordinate axes dilates the zero scalar for one step, but the second power
-- returns the signal instead of annihilating it.
example : ∃ J : ℂ →ₗᵢ[ℂ] WithLp 2 (ℂ × ℂ),
    let U := LinearIsometryEquiv.withLpProdComm 2 ℂ ℂ ℂ
    (0 : End ℂ ℂ).IsUnitaryPowerDilation 1 J U ∧ ¬(0 : End ℂ ℂ).IsUnitaryPowerDilation 2 J U := by
  let J : ℂ →ₗᵢ[ℂ] WithLp 2 (ℂ × ℂ) :=
    { toFun := fun x ↦ toLp 2 (x, (0 : ℂ))
      map_add' := fun x y ↦ by apply (ofLp_injective 2); exact Prod.ext rfl (zero_add _).symm
      map_smul' := fun c x ↦ by apply (ofLp_injective 2); exact Prod.ext rfl (smul_zero c).symm
      norm_map' := WithLp.norm_toLp_fst 2 ℂ ℂ }
  refine ⟨J, ?_, ?_⟩
  · intro k hk x y
    interval_cases k
    · exact J.inner_map_map x y
    · change inner ℂ (toLp 2 (x, (0 : ℂ))) (toLp 2 ((0 : ℂ), y)) = inner ℂ x (0 : ℂ)
      simp
  · intro h
    have he := h 2 le_rfl 1 1
    change inner ℂ (J 1) (J 1) = inner ℂ (1 : ℂ) (0 : ℂ) at he
    rw [J.inner_map_map, inner_zero_right] at he
    simp at he

-- A unitary signal operator requires no extra dimension, at any horizon.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (T : E ≃ₗᵢ[ℂ] E) (N : ℕ) (hN : 0 < N) :
    IsLeast {m : ℕ | ∃ (J : E →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m))
      (U : EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m)),
      T.toLinearEquiv.toLinearMap.IsUnitaryPowerDilation N J U} (finrank ℂ E) := by
  let V := T.toLinearEquiv.toLinearMap
  have hv : V.adjoint ∘ₗ V = 1 := by
    ext x; apply ext_inner_right ℂ; intro y
    change inner ℂ (V.adjoint (V x)) y = inner ℂ x y
    rw [adjoint_inner_left]; exact T.inner_map_map x y
  have h := isLeast_unitaryPowerDilation_dimension V (fun x ↦ (T.norm_map x).le) N hN
  have hz : (1 - V.adjoint ∘ₗ V).range = ⊥ := by rw [hv, sub_self, range_zero]
  rw [hz, finrank_bot, Nat.mul_zero, Nat.add_zero] at h
  exact h

end MathlibExtTest.LinearAlgebra.UnitaryPowerDilation
