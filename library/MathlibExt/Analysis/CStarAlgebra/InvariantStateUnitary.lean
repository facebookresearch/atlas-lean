/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# States equal to one on a unitary group are invariant

Let `π` be a representation of a group by unitaries on a Hilbert space and `ψ` a positive linear
functional on `H →L[ℂ] H` with `ψ (π t) = 1` for all `t`. Then `ψ` is invariant under left
multiplication and under conjugation by every `π t`.

## Main declarations

* `PositiveLinearMap.map_unitary_mul_eq_and_map_conj_eq`
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder

namespace PositiveLinearMap

/-- If `π` is a unitary representation of a group `Γ` on `H`, in the sense that each `π t` is
unitary, and a positive functional `ψ` on `H →L[ℂ] H` takes the value `1` on every `π t`, then
`ψ (π t * x) = ψ x` and `ψ (π t * x * star (π t)) = ψ x`. -/
theorem map_unitary_mul_eq_and_map_conj_eq {Γ H : Type*} [Group Γ] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : Γ →* (H →L[ℂ] H))
    (hπ : ∀ t, π t ∈ unitary (H →L[ℂ] H))
    (ψ : (H →L[ℂ] H) →ₚ[ℂ] ℂ)
    (hψ : ∀ t, ψ (π t) = 1) :
    ∀ t x, ψ (π t * x) = ψ x ∧ ψ (π t * x * star (π t)) = ψ x := by
  intro t x
  have hψ_one : ψ 1 = 1 := by
    simpa using hψ (1 : Γ)
  have hu_star' : π t * star (π t) = 1 := Unitary.mul_star_self_of_mem (hπ t)
  have hψ_star : ψ (star (π t)) = 1 := by
    rw [map_star ψ, hψ t, star_one]
  let v : ψ.PreGNS := ψ.toPreGNS (star (π t - 1))
  have hv_sq : (‖v‖ : ℂ) ^ 2 = 0 := by
    rw [ψ.preGNS_norm_sq]
    dsimp [v]
    rw [star_star, star_sub, star_one, sub_mul, mul_sub, mul_one, one_mul, hu_star']
    simp [hψ_one, hψ t, hψ_star]
  have hv_norm : ‖v‖ = 0 := by
    exact_mod_cast (sq_eq_zero_iff.mp hv_sq)
  have hannihilate (y : H →L[ℂ] H) : ψ ((π t - 1) * y) = 0 := by
    have hnorm : ‖inner ℂ v (ψ.toPreGNS y)‖ = 0 := by
      apply le_antisymm
      · simpa [hv_norm] using
          @norm_inner_le_norm ℂ ψ.PreGNS _ _ _ v (ψ.toPreGNS y)
      · exact norm_nonneg _
    have hi : inner ℂ v (ψ.toPreGNS y) = 0 := norm_eq_zero.mp hnorm
    rw [ψ.preGNS_inner_def] at hi
    dsimp [v] at hi
    simpa using hi
  have hleft (y : H →L[ℂ] H) : ψ (π t * y) = ψ y := by
    have hz := hannihilate y
    rw [sub_mul, one_mul, map_sub] at hz
    exact sub_eq_zero.mp hz
  have hright (y : H →L[ℂ] H) : ψ (y * star (π t)) = ψ y := by
    calc
      ψ (y * star (π t)) = ψ (star (π t * star y)) := by rw [star_mul, star_star]
      _ = star (ψ (π t * star y)) := map_star ψ _
      _ = star (ψ (star y)) := congrArg star (hleft (star y))
      _ = ψ y := by rw [map_star ψ, star_star]
  refine ⟨hleft x, ?_⟩
  calc
    ψ (π t * x * star (π t)) = ψ (π t * (x * star (π t))) := by rw [mul_assoc]
    _ = ψ (x * star (π t)) := hleft _
    _ = ψ x := hright x

end PositiveLinearMap
