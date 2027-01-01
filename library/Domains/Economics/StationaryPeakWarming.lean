/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.CumulativeEmissions
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Stationary warming in the cumulative-emissions model

At a stationary point the reduced equation determines the emissions stock. We separate
that step from the comparative statics of the resulting temperature. The reduction itself
is a hypothesis, and the stationary point need not be a maximum of the trajectory.

## References

* [S. Dietz and F. Venmans, *Cumulative carbon emissions and economic policy: in search of
  general principles* (Proposition 1, equation (28), and Table 3)][dietzVenmans2019].
-/

@[expose] public section

namespace WantedExt.Economics.StationaryPeakWarmingWanted

open MathlibExt.Economics.CumulativeEmissionsWanted

/-- Stationary temperature `ζc/b` before cancelling the abatement-cost slope `ϕ`, with
`b = ε²ζ²γ / ((ρ - n + ε)εϕ)` and `c = effectiveDiscount ρ n η g * φ / ϕ`. -/
noncomputable def stationaryWarming (ρ n η g ε ζ γ φ ϕ : ℝ) : ℝ :=
  ζ * (effectiveDiscount ρ n η g * φ / ϕ) /
    (ε ^ 2 * ζ ^ 2 * γ / ((ρ - n + ε) * ε * ϕ))

/-- For `ρ > n` and `ε, ζ, γ, ϕ > 0` the stationary temperature is
`((ρ - n + ε)/ε) (effectiveDiscount ρ n η g * φ)/(ζγ)`: the slope `ϕ` cancels and the delay factor
`(ρ - n + ε)/ε` stays. No sign condition on the effective discount rate is needed. -/
theorem stationaryWarming_eq {ρ n ε ζ γ ϕ : ℝ} (η g φ : ℝ) (hρ : n < ρ)
    (hε : 0 < ε) (hζ : 0 < ζ) (hγ : 0 < γ) (hϕ : 0 < ϕ) :
    stationaryWarming ρ n η g ε ζ γ φ ϕ =
      (ρ - n + ε) / ε * (effectiveDiscount ρ n η g * φ / (ζ * γ)) := by
  have hd : 0 < ρ - n + ε := add_pos (sub_pos.mpr hρ) hε
  unfold stationaryWarming
  field_simp

private theorem delay_limit (ρ n : ℝ) :
    Filter.Tendsto (fun e : ℝ => (ρ - n + e) / e) Filter.atTop (nhds 1) := by
  have h : Filter.Tendsto (fun e : ℝ => (ρ - n) / e) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have hl := h.add_const 1
  rw [zero_add] at hl
  refine hl.congr' ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun e he => ?_)
  simp only [add_div, div_self he.ne']

/-- **Peak warming at the stationary point when warming is linear in cumulative emissions.**

Let all parameters be real, with `ε, ζ, γ, φ, ϕ, η > 0`, `η ≠ 1`, and `ρ > n`.
Write `a = effectiveDiscount ρ n η gtilde`,
`b = ε²ζ²γ / ((ρ - n + ε)(ε + ϑ)ϕ)`, and `c = aφ/ϕ`.
The quantitative content of the approximation assumptions is imposed explicitly:
at a time `tstar`, the cumulative-emissions path satisfies `S'' = aS' + bS - c`,
and `Tstar = εζS(tstar)/(ε + ϑ)`. These reductions are hypotheses, rather than
consequences asserted here of the model's first-order conditions.

Suppose `ϑ = 0`, `gtilde = g`, and `S'` and `S''` both exist and vanish at `tstar`.
Then
`S(tstar) = ((ρ - n + ε)/ε) (effectiveDiscount ρ n η g * φ)/(ζ²γ)` and
`Tstar = ζS(tstar) = ((ρ - n + ε)/ε) (effectiveDiscount ρ n η g * φ)/(ζγ)`.
The helper `stationaryWarming` denotes `ζc/b` with `ϑ = 0` and `gtilde = g`.
It equals `Tstar`, is unchanged by replacing `ϕ` by any positive value, and,
for every positive factor `r`, multiplying `φ` by `r` multiplies it by `r`,
while multiplying either `ζ` or `γ` by `r` divides it by `r`.
When `Tstar > 0` and `r > 1`, these give a strict rise in `φ` and strict falls
in `ζ` and `γ`. No positivity of `effectiveDiscount` is inferred for arbitrary `g`.
For every positive adjustment rate `e`, the delay factor has absolute error
`|(ρ - n + e)/e - 1| = (ρ - n)/e`, and tends to `1` as `e → +∞`.
The source calls this stationary value optimal peak warming; this statement
makes no assertion of path optimality, trajectory maximality, or convergence.

Source: S. Dietz and F. Venmans, "Cumulative carbon emissions and economic
policy: in search of general principles", Journal of Environmental Economics and
Management 96:108–129, 2019, https://doi.org/10.1016/j.jeem.2019.04.003;
Sections 2–3, Proposition 1 (equation (28)), and Table 3. -/
public theorem cumulativeEmissions_stationaryPeakWarming
    (ε ζ γ φ ϕ n g ρ η : ℝ)
    (hε : 0 < ε) (hζ : 0 < ζ) (hγ : 0 < γ) (hφ : 0 < φ) (hϕ : 0 < ϕ)
    (hη : 0 < η) (hη1 : η ≠ 1) (hρ : n < ρ)
    (gtilde ϑ tstar Tstar : ℝ) (S : ℝ → ℝ)
    (hgtilde : gtilde = g) (hϑ : ϑ = 0)
    (hS : HasDerivAt S 0 tstar)
    (hS' : HasDerivAt (deriv S) 0 tstar)
    (hReduced : deriv (deriv S) tstar =
      effectiveDiscount ρ n η gtilde * deriv S tstar +
        ε ^ 2 * ζ ^ 2 * γ / ((ρ - n + ε) * (ε + ϑ) * ϕ) * S tstar -
          effectiveDiscount ρ n η gtilde * φ / ϕ)
    (hTemperature : Tstar = ε * ζ * S tstar / (ε + ϑ)) :
    S tstar = (ρ - n + ε) / ε *
      (effectiveDiscount ρ n η g * φ / (ζ ^ 2 * γ)) ∧
    Tstar = ζ * S tstar ∧
    Tstar = (ρ - n + ε) / ε *
      (effectiveDiscount ρ n η g * φ / (ζ * γ)) ∧
    stationaryWarming ρ n η g ε ζ γ φ ϕ = Tstar ∧
    (∀ ϕ' : ℝ, 0 < ϕ' → stationaryWarming ρ n η g ε ζ γ φ ϕ' = Tstar) ∧
    (∀ r : ℝ, 0 < r →
      stationaryWarming ρ n η g ε ζ γ (r * φ) ϕ = r * Tstar ∧
      stationaryWarming ρ n η g ε (r * ζ) γ φ ϕ = Tstar / r ∧
      stationaryWarming ρ n η g ε ζ (r * γ) φ ϕ = Tstar / r) ∧
    (∀ r : ℝ, 1 < r → 0 < Tstar →
      Tstar < stationaryWarming ρ n η g ε ζ γ (r * φ) ϕ ∧
      stationaryWarming ρ n η g ε (r * ζ) γ φ ϕ < Tstar ∧
      stationaryWarming ρ n η g ε ζ (r * γ) φ ϕ < Tstar) ∧
    (∀ e : ℝ, 0 < e → |(ρ - n + e) / e - 1| = (ρ - n) / e) ∧
    Filter.Tendsto (fun e : ℝ => (ρ - n + e) / e) Filter.atTop (nhds 1) := by
  have _ := And.intro hη hη1
  have hd : 0 < ρ - n + ε := add_pos (sub_pos.mpr hρ) hε
  rw [hS'.deriv, hS.deriv, hgtilde, hϑ, add_zero, mul_zero, zero_add] at hReduced
  have hb : 0 < ε ^ 2 * ζ ^ 2 * γ / ((ρ - n + ε) * ε * ϕ) := by positivity
  have hs : S tstar = (ρ - n + ε) / ε *
      (effectiveDiscount ρ n η g * φ / (ζ ^ 2 * γ)) := by
    apply mul_left_cancel₀ hb.ne'
    rw [sub_eq_zero.mp hReduced.symm]
    field_simp
  have ht : Tstar = ζ * S tstar := by
    rw [hTemperature, hϑ, add_zero]
    field_simp
  have hpeak : Tstar = (ρ - n + ε) / ε *
      (effectiveDiscount ρ n η g * φ / (ζ * γ)) := by
    rw [ht, hs]
    field_simp
  have scale (r : ℝ) (hr : 0 < r) :
      stationaryWarming ρ n η g ε ζ γ (r * φ) ϕ = r * Tstar ∧
      stationaryWarming ρ n η g ε (r * ζ) γ φ ϕ = Tstar / r ∧
      stationaryWarming ρ n η g ε ζ (r * γ) φ ϕ = Tstar / r := by
    rw [stationaryWarming_eq η g _ hρ hε hζ hγ hϕ,
      stationaryWarming_eq η g _ hρ hε (mul_pos hr hζ) hγ hϕ,
      stationaryWarming_eq η g _ hρ hε hζ (mul_pos hr hγ) hϕ, hpeak]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp
  have independent (v : ℝ) (hv : 0 < v) : stationaryWarming ρ n η g ε ζ γ φ v = Tstar :=
    (stationaryWarming_eq η g φ hρ hε hζ hγ hv).trans hpeak.symm
  refine ⟨hs, ht, hpeak, independent ϕ hϕ, independent, scale, ?_, ?_, delay_limit ρ n⟩
  · intro r hr hpos
    obtain ⟨h₁, h₂, h₃⟩ := scale r (zero_lt_one.trans hr)
    rw [h₁, h₂, h₃]
    exact ⟨lt_mul_of_one_lt_left hpos hr, div_lt_self hpos hr, div_lt_self hpos hr⟩
  · intro e he
    rw [add_div, div_self he.ne', add_sub_cancel_right,
      abs_of_pos (div_pos (sub_pos.mpr hρ) he)]

end WantedExt.Economics.StationaryPeakWarmingWanted
