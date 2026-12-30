/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.TwoPatchPredationDispersalExtinction
import Domains.Biology.Ecology.TwoPatchPredationDispersalStability
import Mathlib.Tactic

/-! # The two-patch predation-driven dispersal model on concrete parameters

* Predator extinction: with $r = 1$, $a_i = 3$, $K_i = 1$ and $d_i = 2$, so that
  $\mu_i = 2 > K_i$, the field at $(1, 1, 1, 1)$ is computed from the equation lemmas, the
  boundary equilibrium $(1, 0, 1, 0)$ is Lyapunov stable, the state $(1, 1, 1, 1)$ is not an
  equilibrium, every solution from $\mathbb{R}_+^4$ stays there, is bounded and has
  $\limsup x_1 \le 1$, and those with positive prey densities converge to $(1, 0, 1, 0)$.
* Local stability: with $r = 1$, $a_i = 2$, $K_i = 2$ and $d_i = 1$, so that $\mu_i = 1$,
  $\nu_i = 1/2$ and $(K_i - 1)/2 = 1/2 < \mu_i$, the equilibrium $(1, 1/2, 1, 1/2)$ is locally
  exponentially stable for the dispersal constants $3$ and $5$.
* Instability: with $r = 1$, $a_i = 11$, $K_i = 10$ and $d_i = 1$, so that $\mu_i = 1/10$,
  $\nu_i = 99/1000$ and the weighted sum is $4/25 > 0$, the equilibrium
  $(1/10, 99/1000, 1/10, 99/1000)$ is unstable for the dispersal constants $1$ and $2$.
* Balanced dispersal: with $r = 4$, $a_1 = 11$, $K_1 = 10$, $a_2 = 2$, $K_2 = 2$ and $d_i = 1$,
  so that $\mu = (1/10, 1)$, $\nu = (99/1000, 2)$ and the weighted sum is $-23/25 < 0$, the
  equilibrium $(1/10, 99/1000, 1, 2)$ is locally exponentially stable for the dispersal constants
  $\rho_i = R \mu_i (1 + \mu_i)$ with $R$ large.
-/

open Filter Topology

namespace DomainsTest.Biology.Ecology.TwoPatchPredationDispersal

open Domains.Biology.Ecology.TwoPatchPredationDispersal MathlibExt.Analysis.ODE

/-! ### Predator extinction -/

private noncomputable def P₁ : Params where
  r := 1
  a₁ := 3
  a₂ := 3
  K₁ := 1
  K₂ := 1
  d₁ := 2
  d₂ := 2
  r_pos := one_pos
  a₁_pos := by norm_num
  a₂_pos := by norm_num
  K₁_pos := one_pos
  K₂_pos := one_pos
  d₁_pos := two_pos
  d₂_pos := two_pos

-- The prey and predator rates of change in patch 1 at `(1, 1, 1, 1)`.
example : P₁.field 1 1 ![1, 1, 1, 1] 0 = -3 / 2 := by
  rw [Params.field_apply_zero]
  norm_num [P₁]

example : P₁.field 1 1 ![1, 1, 1, 1] 1 = -1 / 2 := by
  rw [Params.field_apply_one]
  norm_num [P₁]

example : IsLyapunovStable (P₁.field 1 2) ![1, 0, 1, 0] :=
  (P₁.predatorExtinction (ρ₁ := 1) (ρ₂ := 2) (by norm_num) (by norm_num) (by norm_num [P₁])
    (by norm_num [P₁])).1

-- There is no equilibrium with all densities positive, for instance not `(1, 1, 1, 1)`.
example : P₁.field 1 2 ![1, 1, 1, 1] ≠ 0 :=
  (P₁.predatorExtinction (ρ₁ := 1) (ρ₂ := 2) (by norm_num) (by norm_num) (by norm_num [P₁])
    (by norm_num [P₁])).2.2 _ fun i => by fin_cases i <;> norm_num

-- Every solution starting in `ℝ⁴₊` stays in `ℝ⁴₊`, is bounded and has `limsup x₁ ≤ 1`.
example (z : ℝ → Fin 4 → ℝ) (hz : IsForwardSolution (P₁.field 1 2) z) (h0 : ∀ i, 0 ≤ z 0 i) :
    (∀ t, 0 ≤ t → ∀ i, 0 ≤ z t i) ∧ (∃ B, ∀ t, 0 ≤ t → ‖z t‖ ≤ B) ∧
      limsup (fun t => z t 0) atTop ≤ 1 := by
  obtain ⟨h1, h2, h3, -⟩ := P₁.invariance_and_bounds (by norm_num) (by norm_num) hz h0
  exact ⟨h1, h2, h3⟩

-- Every solution starting in `ℝ⁴₊` with positive prey densities converges to `(1, 0, 1, 0)`.
example (z : ℝ → Fin 4 → ℝ) (hz : IsForwardSolution (P₁.field 1 2) z) (h0 : ∀ i, 0 ≤ z 0 i)
    (hx₁ : 0 < z 0 0) (hx₂ : 0 < z 0 2) : Tendsto z atTop (𝓝 ![1, 0, 1, 0]) :=
  (P₁.predatorExtinction (ρ₁ := 1) (ρ₂ := 2) (by norm_num) (by norm_num) (by norm_num [P₁])
    (by norm_num [P₁])).2.1 z hz h0 hx₁ hx₂

/-! ### Local stability -/

private noncomputable def P₂ : Params where
  r := 1
  a₁ := 2
  a₂ := 2
  K₁ := 2
  K₂ := 2
  d₁ := 1
  d₂ := 1
  r_pos := one_pos
  a₁_pos := two_pos
  a₂_pos := two_pos
  K₁_pos := two_pos
  K₂_pos := two_pos
  d₁_pos := one_pos
  d₂_pos := one_pos

example : IsLocallyExponentiallyStable (P₂.field 3 5) ![1, 1 / 2, 1, 1 / 2] :=
  P₂.interiorEquilibrium_stable (d := 1) rfl rfl (by norm_num [P₂]) (by norm_num [P₂])
    (by norm_num [P₂]) (by norm_num [P₂]) (by norm_num [P₂]) (by norm_num [P₂])
    (by norm_num [P₂]) (by norm_num [P₂]) (by norm_num) (by norm_num)

/-! ### Instability -/

private noncomputable def P₃ : Params where
  r := 1
  a₁ := 11
  a₂ := 11
  K₁ := 10
  K₂ := 10
  d₁ := 1
  d₂ := 1
  r_pos := one_pos
  a₁_pos := by norm_num
  a₂_pos := by norm_num
  K₁_pos := by norm_num
  K₂_pos := by norm_num
  d₁_pos := one_pos
  d₂_pos := one_pos

example : ∃ ε > 0, ∀ δ > 0, ∃ x₀ : Fin 4 → ℝ,
    ‖x₀ - ![1 / 10, 99 / 1000, 1 / 10, 99 / 1000]‖ < δ ∧ ∃ T : ℝ, 0 ≤ T ∧
      ∃ x : ℝ → Fin 4 → ℝ, x 0 = x₀ ∧ (∀ t ∈ Set.Icc 0 T, HasDerivAt x (P₃.field 1 2 (x t)) t) ∧
        ε ≤ ‖x T - ![1 / 10, 99 / 1000, 1 / 10, 99 / 1000]‖ :=
  P₃.interiorEquilibrium_unstable (d := 1) rfl rfl (by norm_num [P₃]) (by norm_num [P₃])
    (by norm_num [P₃]) (by norm_num [P₃]) (by norm_num [P₃]) (by norm_num [P₃])
    (by norm_num [P₃]) 1 2

/-! ### Balanced dispersal -/

private noncomputable def P₄ : Params where
  r := 4
  a₁ := 11
  a₂ := 2
  K₁ := 10
  K₂ := 2
  d₁ := 1
  d₂ := 1
  r_pos := by norm_num
  a₁_pos := by norm_num
  a₂_pos := two_pos
  K₁_pos := by norm_num
  K₂_pos := two_pos
  d₁_pos := one_pos
  d₂_pos := one_pos

example : ∀ᶠ R in atTop, IsLocallyExponentiallyStable
    (P₄.field (R * (1 / 10 * (1 + 1 / 10))) (R * (1 * (1 + 1)))) ![1 / 10, 99 / 1000, 1, 2] :=
  P₄.interiorEquilibrium_stable_balanced (d := 1) rfl rfl (by norm_num [P₄]) (by norm_num [P₄])
    (by norm_num [P₄]) (by norm_num [P₄]) (by norm_num [P₄]) (by norm_num [P₄])
    (by norm_num [P₄])

end DomainsTest.Biology.Ecology.TwoPatchPredationDispersal
