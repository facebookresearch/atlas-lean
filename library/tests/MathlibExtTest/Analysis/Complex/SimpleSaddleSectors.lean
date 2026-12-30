/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.SimpleSaddleSectors
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-!
# Tests for the descending sectors at a simple saddle

* A straight sector of positive radius is a curvilinear sector.
* The vertex is never in a curvilinear sector.
* A set is not a curvilinear sector of opening angle `π / 2` at the same vertex for two opposite
  bisecting directions.
* At a simple saddle, the rays whose direction is less than `π / 4` away from `π / 2 - φ / 2` start
  in the region `|F z| < |F ζ|`.
* `1 + i z ^ 2` has a simple saddle at `0` with `q = 1` and `φ = π / 2`, so its modulus descends
  along the direction `π / 4`. This pins the sign of `φ / 2`: the opposite sign would give the
  direction `3 π / 4`, along which the modulus `|1 + t ^ 2|` ascends.
-/

@[expose] public section

open Complex Filter Metric Set Topology
open scoped Real

open MathlibExt.Analysis.Complex
open WantedExt.Combinatorics.HolomorphicModulusSaddleWanted

namespace MathlibExtTest.Analysis.Complex.SimpleSaddleSectors

/-- A straight sector of positive radius is a curvilinear sector with vertex `0`. -/
example {α β r : ℝ} (hr : 0 < r) : IsCurvilinearSector (openSector α β r) 0 α β :=
  ⟨id, r, hr, differentiableOn_id, injOn_id _, rfl, deriv_id 0, (image_id _).symm⟩

/-- The vertex is not in a curvilinear sector. -/
example {S : Set ℂ} {ζ : ℂ} {α β : ℝ} (hS : IsCurvilinearSector S ζ α β) : ζ ∉ S := by
  obtain ⟨h, r, hr, -, hinj, rfl, -, rfl⟩ := hS
  rintro ⟨w, ⟨ρ, θ, hρ, hρr, -, rfl⟩, hw⟩
  have hmem : (ρ * exp (θ * I) : ℂ) ∈ ball (0 : ℂ) r := by
    simpa [norm_exp_ofReal_mul_I, abs_of_pos hρ] using hρr
  have := hinj hmem (mem_ball_self hr) hw
  simp [hρ.ne'] at this

/-- The bisecting direction is determined by the set: no set is a curvilinear sector of opening
angle `π / 2` at `ζ` both for `α` and for the opposite direction `α + π`. -/
example {S : Set ℂ} {ζ : ℂ} {α : ℝ} (h₁ : IsCurvilinearSector S ζ α (π / 2))
    (h₂ : IsCurvilinearSector S ζ (α + π) (π / 2)) : False := by
  have hin := h₁.eventually_ray_mem (θ := α) (by simp [Real.pi_pos])
  have hout := h₂.eventually_ray_notMem (θ := α) fun k ↦ by
    have hodd : (1 : ℝ) ≤ |1 + 2 * (k : ℝ)| := by
      exact_mod_cast Int.one_le_abs (show (1 + 2 * k : ℤ) ≠ 0 by omega)
    have : |α - (α + π) - 2 * π * k| = π * |1 + 2 * (k : ℝ)| := by
      rw [show α - (α + π) - 2 * π * k = -(π * (1 + 2 * k)) by ring, abs_neg, abs_mul,
        abs_of_pos Real.pi_pos]
    rw [this]
    nlinarith [Real.pi_pos]
  obtain ⟨t, ht₁, ht₂⟩ := (hin.and hout).exists
  exact ht₂ ht₁

/-- At a simple saddle `ζ` of `|F|` with `F''(ζ) / (2 F(ζ)) = q e^{iφ}` and `q > 0`, the modulus is
below `|F ζ|` along every ray from `ζ` whose direction is less than `π / 4` away from
`π / 2 - φ / 2`, close to `ζ`. -/
theorem eventually_norm_lt_of_simple_saddle {F : ℂ → ℂ} {s : Set ℂ} {ζ : ℂ}
    (hζ : (IsHolomorphicModulusSaddle F s ζ 1).1) {q φ θ : ℝ} (hq : 0 < q)
    (hφ : iteratedDeriv 2 F ζ / (2 * F ζ) = q * exp (φ * I))
    (hθ : |θ - (π / 2 - φ / 2)| < π / 4) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ‖F (ζ + t * exp (θ * I))‖ < ‖F ζ‖ := by
  obtain ⟨U, -, -, -, S₁, S₂, hU, -, h₁, -⟩ :=
    exists_two_descending_sectors_of_simple_saddle hζ hq hφ univ_mem
  filter_upwards [h₁.eventually_ray_mem (θ := θ) (by linarith)] with t ht
  exact (hU.symm.subset (Or.inl ht)).2

/-- The derivatives of positive order of `z ↦ 1 + i z ^ 2` at `0`. -/
theorem iteratedDeriv_one_add_I_mul_sq_zero {j : ℕ} (hj : 0 < j) :
    iteratedDeriv j (fun z : ℂ ↦ 1 + I * z ^ 2) 0 = if j = 2 then 2 * I else 0 := by
  rw [iteratedDeriv_const_add hj, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero (𝕜 := ℂ)]
  split_ifs <;> simp [Nat.factorial, mul_comm]

/-- `0` is a simple saddle of `|1 + i z ^ 2|`. -/
theorem simple_saddle_one_add_I_mul_sq :
    (IsHolomorphicModulusSaddle (fun z : ℂ ↦ 1 + I * z ^ 2) univ 0 1).1 := by
  refine (IsHolomorphicModulusSaddle _ _ _ _).2.2 ⟨isOpen_univ, mem_univ _, by fun_prop, le_rfl,
    by norm_num, fun j hj1 hjp ↦ ?_, ?_⟩
  · rw [iteratedDeriv_one_add_I_mul_sq_zero (by omega)]
    simp [show j ≠ 2 by omega]
  · rw [iteratedDeriv_one_add_I_mul_sq_zero (by omega)]
    simp

/-- The modulus of `1 + i z ^ 2` descends from `0` along the direction `π / 4`. -/
example : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖1 + I * (t * exp ((π / 4 : ℝ) * I)) ^ 2‖ < 1 := by
  have h := eventually_norm_lt_of_simple_saddle (q := 1) (φ := π / 2) (θ := π / 4)
    simple_saddle_one_add_I_mul_sq one_pos
    (by
      rw [iteratedDeriv_one_add_I_mul_sq_zero (by omega)]
      push_cast
      rw [exp_pi_div_two_mul_I]
      simp)
    (by
      rw [show π / 4 - (π / 2 - π / 2 / 2) = 0 by ring, abs_zero]
      positivity)
  simpa using h

/-- Along the direction `3 π / 4` the modulus of `1 + i z ^ 2` ascends from `0`. -/
example {t : ℝ} (ht : 0 < t) : 1 < ‖1 + I * (t * exp ((3 * π / 4 : ℝ) * I)) ^ 2‖ := by
  have hsq : I * (t * exp ((3 * π / 4 : ℝ) * I)) ^ 2 = ((t ^ 2 : ℝ) : ℂ) := by
    have hexp : exp ((3 * π / 4 : ℝ) * I) ^ 2 = -I := by
      rw [← exp_nat_mul, show ((2 : ℕ) : ℂ) * ((3 * π / 4 : ℝ) * I) = π * I + π / 2 * I by
        push_cast; ring, exp_add, exp_pi_mul_I, exp_pi_div_two_mul_I]
      ring
    rw [mul_pow, hexp]
    push_cast
    linear_combination -(t : ℂ) ^ 2 * I_sq
  rw [hsq, ← ofReal_one, ← ofReal_add, norm_real, Real.norm_of_nonneg (by positivity)]
  nlinarith [sq_pos_of_pos ht]

end MathlibExtTest.Analysis.Complex.SimpleSaddleSectors
