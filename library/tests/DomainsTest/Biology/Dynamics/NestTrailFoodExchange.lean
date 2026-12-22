/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.NestTrailFoodExchange
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.NormNum

/-!
# Tests for global stability of the nest–trail food-exchange model

With rates `α = 1`, `β = 2`, `γ = 3` and populations `M = 2`, `N = 1`, the tests
exercise every conclusion of `global_stability` on non-degenerate instances: the
equilibrium lies in the square and differs from the origin and from the center of
the square, two zeros in the square coincide, the solution from the interior point
`(1/4, 3/4)` is in the square at time `1/2`, every solution from the square is
eventually within distance `1/10` of the equilibrium, and a solution of period `2`
is the constant equilibrium.

Source: A. Valentine, D. M. Gordon and A. Bizyaeva, "Mixed-feedback oscillations in the foraging
dynamics of arboreal turtle ants", 2025 IEEE 64th Conference on Decision and Control (CDC),
3806–3811, Section 2 and Theorems 3.1, 4.1–4.2, doi:10.1109/cdc57313.2025.11312995
(arXiv:2504.11551).
-/

@[expose] public section

namespace DomainsTest.Biology.NestTrailFoodExchange

open Filter Topology
open WantedExt.Biology.NestTrailFoodExchangeWanted

private theorem stab :
    let f := field 1 2 3 2 1
    let e := equilibrium 1 2 3 2 1
    (e ∈ square ∧ f e = 0) ∧
      (∀ x ∈ square, f x = 0 → x = e) ∧
      (∀ x₀ ∈ square, ∃ z : ℝ → ℝ × ℝ,
        z 0 = x₀ ∧ IsIntegralCurveOn z (fun _ => f) (Set.Ici 0)) ∧
      (∀ T : ℝ, 0 ≤ T → ∀ z : ℝ → ℝ × ℝ,
        IsIntegralCurveOn z (fun _ => f) (Set.Icc 0 T) → z 0 ∈ square →
          ∀ t ∈ Set.Icc 0 T, z t ∈ square) ∧
      (∀ z : ℝ → ℝ × ℝ, IsIntegralCurveOn z (fun _ => f) (Set.Ici 0) →
        z 0 ∈ square →
        Tendsto z atTop (𝓝 e) ∧
          ∀ T : ℝ, 0 < T → (∀ t : ℝ, 0 ≤ t → z (t + T) = z t) →
            ∀ t : ℝ, 0 ≤ t → z t = e) :=
  global_stability 1 2 3 2 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem fst_zero : Prod.fst (0 : ℝ × ℝ) = (0 : ℝ) := rfl

example : equilibrium 1 2 3 2 1 ∈ square := by
  obtain ⟨⟨hmem, -⟩, -, -, -, -⟩ := stab
  exact hmem

example : equilibrium 1 2 3 2 1 ≠ (0, 0) := by
  obtain ⟨⟨-, hfz⟩, -, -, -, -⟩ := stab
  intro hcon
  have h10 : (field 1 2 3 2 1 (0, 0)).1 = (1 : ℝ) := by
    show (1 : ℝ) * (1 - 0) - 2 * (2 / 1) * 0 * 0 = _
    norm_num
  rw [hcon] at hfz
  have h1 := congrArg Prod.fst hfz
  rw [h10, fst_zero] at h1
  norm_num at h1

example : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ≠ equilibrium 1 2 3 2 1 := by
  obtain ⟨⟨-, hfz⟩, -, -, -, -⟩ := stab
  intro hcon
  have hhalf1 : (field 1 2 3 2 1 (1 / 2, 1 / 2)).1 = (-1 / 2 : ℝ) := by
    show (1 : ℝ) * (1 - 1 / 2) - 2 * (2 / 1) * (1 / 2) * (1 / 2) = _
    norm_num
  have hfz' : field 1 2 3 2 1 (1 / 2, 1 / 2) = 0 := by
    rw [hcon]
    exact hfz
  have h1 := congrArg Prod.fst hfz'
  rw [hhalf1, fst_zero] at h1
  norm_num at h1

example (x y : ℝ × ℝ) (hx : x ∈ square) (hy : y ∈ square)
    (hfx : field 1 2 3 2 1 x = 0) (hfy : field 1 2 3 2 1 y = 0) : x = y := by
  obtain ⟨-, huniq, -, -, -⟩ := stab
  have hx' := huniq x hx hfx
  have hy' := huniq y hy hfy
  rw [hx', hy']

example : ∃ z : ℝ → ℝ × ℝ,
    z 0 = ((1 / 4 : ℝ), (3 / 4 : ℝ)) ∧ z (1 / 2) ∈ square := by
  obtain ⟨-, -, hex, hinv, -⟩ := stab
  have hx₀ : ((1 / 4 : ℝ), (3 / 4 : ℝ)) ∈ square :=
    Set.mk_mem_prod ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  obtain ⟨z, hz0, hz⟩ := hex _ hx₀
  refine ⟨z, hz0, ?_⟩
  have hzIcc : IsIntegralCurveOn z (fun _ => field 1 2 3 2 1) (Set.Icc 0 1) :=
    hz.mono Set.Icc_subset_Ici_self
  have hz0sq : z 0 ∈ square := by
    rw [hz0]
    exact hx₀
  exact hinv 1 zero_le_one z hzIcc hz0sq (1 / 2) ⟨by norm_num, by norm_num⟩

example (z : ℝ → ℝ × ℝ)
    (hz : IsIntegralCurveOn z (fun _ => field 1 2 3 2 1) (Set.Ici 0))
    (hz0 : z 0 ∈ square) :
    ∃ T₀, ∀ t ≥ T₀, dist (z t) (equilibrium 1 2 3 2 1) < 1 / 10 := by
  obtain ⟨-, -, -, -, hconv⟩ := stab
  obtain ⟨hlim, -⟩ := hconv z hz hz0
  have hev := (Metric.tendsto_nhds.mp hlim) (1 / 10) (by norm_num)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 hev
  exact ⟨T₀, fun t ht => hT₀ t ht⟩

example (z : ℝ → ℝ × ℝ)
    (hz : IsIntegralCurveOn z (fun _ => field 1 2 3 2 1) (Set.Ici 0))
    (hz0 : z 0 ∈ square) (hper : ∀ t : ℝ, 0 ≤ t → z (t + 2) = z t) :
    z 3 = equilibrium 1 2 3 2 1 := by
  obtain ⟨-, -, -, -, hconv⟩ := stab
  obtain ⟨-, hper'⟩ := hconv z hz hz0
  exact hper' 2 (by norm_num) hper 3 (by norm_num)

end DomainsTest.Biology.NestTrailFoodExchange
