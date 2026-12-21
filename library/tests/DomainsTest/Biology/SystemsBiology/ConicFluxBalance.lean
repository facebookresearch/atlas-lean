/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.ConicFluxBalance

/-!
# Tests for the second-order cone representation of Michaelis–Menten flux bounds

Examples of `le_mmRate_iff`, `convex_setOf_le_mmRate`, `convex_cfba`, `not_convex_setOf_le_prod`,
`convex_setOf_le_prod_rpow` and `le_prod_rpow_half_iff`: a concrete flux bound in its hyperbolic
and cone forms, convex combinations of feasible points, a two-reaction network, the two-substrate
product bound, a three-substrate geometric-mean surrogate, and the equal-weight geometric-mean
bound.
-/

open MathlibExt.Biology.Dynamics.MichaelisMenten Domains.Biology.SystemsBiology.ConicFluxBalance
open scoped Matrix

namespace DomainsTest.Biology.SystemsBiology.ConicFluxBalance

-- With `V = 2`, `K = 1` and `z = 1` the rate law is `1`, so the flux `v = 1/2` is feasible and
-- satisfies the hyperbolic constraint `2 ≤ (2 - 1/2) (1 + 1)`.
example : (2 : ℝ) * 1 ≤ (2 - 1 / 2) * (1 + 1) ∧ 0 ≤ (2 : ℝ) - 1 / 2 := by
  refine ((le_mmRate_iff (V := 2) (K := 1) (z := 1) (v := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)).1).1 ?_
  norm_num [mmRate]

-- The same flux in the cone form.
example : ‖(!₂[2 * √(2 * 1), (2 - 1 / 2) - (1 + 1)] : EuclideanSpace ℝ (Fin 2))‖ ≤
    (2 - 1 / 2) + (1 + 1) := by
  refine ((le_mmRate_iff (V := 2) (K := 1) (z := 1) (v := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)).2).1 ?_
  norm_num [mmRate]

-- The flux `v = 2` equals the maximal rate, so it violates the bound at every concentration.
example (z : ℝ) (hz : 0 ≤ z) : ¬ (2 : ℝ) ≤ mmRate 2 1 z := fun h => by
  have := ((le_mmRate_iff (by norm_num : (0 : ℝ) < 2) one_pos hz).1.1 h).1
  norm_num at this

-- A convex combination of two feasible pairs is feasible.
example {V K v₁ z₁ v₂ z₂ : ℝ} (hV : 0 < V) (hK : 0 < K) (hv₁ : 0 ≤ v₁) (hz₁ : 0 ≤ z₁)
    (h₁ : v₁ ≤ mmRate V K z₁) (hv₂ : 0 ≤ v₂) (hz₂ : 0 ≤ z₂) (h₂ : v₂ ≤ mmRate V K z₂) :
    (v₁ + v₂) / 2 ≤ mmRate V K ((z₁ + z₂) / 2) := by
  have h := convex_setOf_le_mmRate hV hK (x := (v₁, z₁)) (y := (v₂, z₂)) ⟨hv₁, hz₁, h₁⟩
    ⟨hv₂, hz₂, h₂⟩ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h' : 2⁻¹ * v₁ + 2⁻¹ * v₂ ≤ mmRate V K (2⁻¹ * z₁ + 2⁻¹ * z₂) := by simpa using h.2.2
  calc (v₁ + v₂) / 2 = 2⁻¹ * v₁ + 2⁻¹ * v₂ := by ring
    _ ≤ mmRate V K (2⁻¹ * z₁ + 2⁻¹ * z₂) := h'
    _ = mmRate V K ((z₁ + z₂) / 2) := by congr 1; ring

-- A two-reaction network `S = (1, -1)` limited by Michaelis–Menten kinetics in one metabolite.
example : Convex ℝ {p : (Fin 2 → ℝ) × (Fin 1 → ℝ) | !![(1 : ℝ), -1] *ᵥ p.1 = 0 ∧
    (∀ j, 0 ≤ p.1 j ∧ p.1 j ≤ 10) ∧ (∀ m, 0 ≤ p.2 m ∧ 0 ≤ p.2 m ∧ p.2 m ≤ 5) ∧
    ∀ i ∈ (Set.univ : Set (Fin 2)), 0 ≤ p.1 i ∧ p.1 i ≤ mmRate 3 1 (p.2 0)} :=
  convex_cfba !![(1 : ℝ), -1] 0 (fun _ => 10) 0 (fun _ => 5) Set.univ (fun _ => 0)
    (fun _ => 3) (fun _ => 1) (fun _ _ => by norm_num) (fun _ _ => one_pos)

-- The product bound for two substrates is not convex.
example : ¬ Convex ℝ {x : ℝ × (Fin 2 → ℝ) | (∀ k, 0 ≤ x.2 k) ∧ 0 ≤ x.1 ∧ x.1 ≤ ∏ k, x.2 k} :=
  not_convex_setOf_le_prod le_rfl

-- The three-substrate surrogate with weights `1/2, 1/4, 1/4` defines a convex set, unlike the
-- product bound.
example : Convex ℝ {x : ℝ × (Fin 3 → ℝ) |
    (∀ k, 0 ≤ x.2 k) ∧ 0 ≤ x.1 ∧ x.1 ≤ ∏ k, x.2 k ^ (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) k} :=
  convex_setOf_le_prod_rpow (fun k => by fin_cases k <;> norm_num)
    (by simp [Fin.sum_univ_three]; norm_num)

-- The equal-weight geometric-mean bound `1 ≤ 1^(1/2) 1^(1/2)` in its cone form `‖(2, 0)‖ ≤ 2`.
example : ‖(!₂[2 * 1, (![1, 1] : Fin 2 → ℝ) 0 - (![1, 1] : Fin 2 → ℝ) 1] :
    EuclideanSpace ℝ (Fin 2))‖ ≤ (![1, 1] : Fin 2 → ℝ) 0 + (![1, 1] : Fin 2 → ℝ) 1 :=
  (le_prod_rpow_half_iff (v := 1) (w := ![1, 1]) zero_le_one
    (fun k => by fin_cases k <;> norm_num)).1 (by simp)

end DomainsTest.Biology.SystemsBiology.ConicFluxBalance
