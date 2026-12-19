/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Decomposition of a variant's growth advantage into transmissibility and immune evasion

Consider a resident (wild-type) variant with transmission rate `β > 0` in a
population where a fraction `S ∈ (0, 1]` is susceptible to it, and a new variant
whose intrinsic transmissibility is higher by a factor `1 + τ` (`τ > -1`) and
which evades a fraction `ε ∈ [0, 1]` of the protective immunity against the
resident variant. If both variants are removed at the same rate, the difference
of their per-capita net growth rates, the growth advantage, is
`ρ = (1 + τ) * β * (S + ε * (1 - S)) - β * S`. With generation time `D > 0`,
effective reproduction number `Rw = β * S * D` of the resident variant, and
immune fraction `Ω = 1 - S`, the normalized advantage satisfies
`ρ * D / Rw = (1 + τ) * (1 + ε * Ω / (1 - Ω)) - 1`, and for `Ω ∈ (0, 1)` this
can be solved for either mechanism given the other. For fixed `ρ > 0`, `D`,
`Rw` and `Ω ∈ (0, 1)`, immune evasion and the transmissibility increase trade
off: `ε` is strictly decreasing in `τ`, with the closed forms at `τ = 0` and
`ε = 0`; a pair is admissible (`ε ≤ 1`) exactly for
`1 + τ ≥ (1 - Ω) * (1 + ρ * D / Rw)`; and, when `1 + τ < 1 + ρ * D / Rw`, the evasion
needed to explain a fixed advantage strictly decreases as population immunity `Ω` increases.

`growthAdvantage_decomposition` proves the normalized identity by clearing
denominators, solves it for `ε` and for `1 + τ` (using `0 < Ω`, hence
`Ω ∈ (0, 1)`), and, for `ρ > 0`, proves the tradeoff (`ε` strictly
antitone in `τ` on `Set.Ioi (-1)`), the closed forms at `τ = 0` and `ε = 0`,
the admissibility equivalence, and the strict decrease of the required evasion
in `Ω` on `Set.Ioo 0 1` when `1 + τ < 1 + ρ * D / Rw`. The setup bound
`ε ≤ 1` is not assumed: it is the left-hand side of the admissibility
equivalence. The normalized identity and the solved forms assume no sign
condition on `ρ`; only the consequences assume `ρ > 0`.

Sources: R. Viana et al., "Rapid epidemic expansion of the SARS-CoV-2 Omicron
variant in southern Africa", Nature 603 (2022), 679–686, Methods (growth
advantage and its relationship to transmissibility and immune evasion) and
Fig. 4, doi:10.1038/s41586-022-04411-y, PMCID: PMC8942855.
-/

namespace Domains.Biology.Epidemiology.GrowthAdvantageDecomposition

/-- **Decomposition of a variant's growth advantage into transmissibility and
immune evasion** (Viana et al. 2022, Methods and Fig. 4). For a resident variant
with transmission rate `β > 0` and susceptible fraction `S ∈ (0, 1]`, a new
variant with transmissibility factor `1 + τ` (`τ > -1`) and evasion fraction
`ε ≥ 0`, generation time `D > 0`, growth advantage
`ρ = (1 + τ) * β * (S + ε * (1 - S)) - β * S`, resident effective
reproduction number `Rw = β * S * D`, and immune fraction `Ω = 1 - S`: the
normalized identity `ρ * D / Rw = (1 + τ) * (1 + ε * Ω / (1 - Ω)) - 1` holds,
for `0 < Ω` both explicit solutions hold, and for `0 < Ω` with `ρ > 0` the
transmissibility–evasion tradeoff (`ε` strictly decreasing in `τ`), the closed
forms at `τ = 0` and `ε = 0`, the admissibility equivalence, and, for
`1 + τ < 1 + ρ * D / Rw`, the decrease of the required evasion in `Ω` hold.

Source: Viana et al. (2022), Methods and Fig. 4. -/
public theorem growthAdvantage_decomposition (β S τ ε D ρ Rw Ω : ℝ)
    (hβ : 0 < β)
    (hS0 : 0 < S) (hS1 : S ≤ 1)
    (hτ : -1 < τ)
    (hε : 0 ≤ ε)
    (hD : 0 < D)
    (hρ : ρ = (1 + τ) * β * (S + ε * (1 - S)) - β * S)
    (hRw : Rw = β * S * D)
    (hΩ : Ω = 1 - S) :
    (ρ * D / Rw = (1 + τ) * (1 + ε * Ω / (1 - Ω)) - 1)
      ∧ (0 < Ω →
        (ε = (1 - Ω) / Ω * ((1 + ρ * D / Rw) / (1 + τ) - 1))
        ∧ (1 + τ = (1 + ρ * D / Rw) / (1 + ε * Ω / (1 - Ω)))
        ∧ (0 < ρ →
          StrictAntiOn
            (fun t : ℝ => (1 - Ω) / Ω * ((1 + ρ * D / Rw) / (1 + t) - 1))
            (Set.Ioi (-1))
          ∧ (τ = 0 → ε = (1 - Ω) * ρ * D / (Ω * Rw))
          ∧ (ε = 0 → τ = ρ * D / Rw)
          ∧ (ε ≤ 1 ↔ (1 - Ω) * (1 + ρ * D / Rw) ≤ 1 + τ)
          ∧ ((1 + τ < 1 + ρ * D / Rw) → StrictAntiOn
            (fun ω : ℝ => (1 - ω) / ω * ((1 + ρ * D / Rw) / (1 + τ) - 1))
            (Set.Ioo 0 1)))) := by
  have hRwpos : 0 < Rw := by
    rw [hRw]
    positivity
  have hu : (0 : ℝ) < 1 + τ := by linarith
  have key : ρ * D / Rw = (1 + τ) * (1 + ε * Ω / (1 - Ω)) - 1 := by
    have hS' : S ≠ 0 := hS0.ne'
    have hβ' : β ≠ 0 := hβ.ne'
    have hD' : D ≠ 0 := hD.ne'
    have hSS : (1 : ℝ) - (1 - S) = S := by ring
    rw [hρ, hRw, hΩ, hSS]
    field_simp
  refine ⟨key, fun hΩpos => ?_⟩
  have hΩlt : Ω < 1 := by
    rw [hΩ]
    linarith
  have hΩnn : (0 : ℝ) ≤ Ω := by
    rw [hΩ]
    linarith
  have hv : (0 : ℝ) < 1 - Ω := by linarith
  have hK : 1 + ρ * D / Rw = (1 + τ) * (1 + ε * Ω / (1 - Ω)) := by
    linear_combination key
  have hM : (1 + ρ * D / Rw) / (1 + τ) = 1 + ε * Ω / (1 - Ω) := by
    have hu' : (1 : ℝ) + τ ≠ 0 := hu.ne'
    rw [hK]
    field_simp
  have hE : ε = (1 - Ω) / Ω * ((1 + ρ * D / Rw) / (1 + τ) - 1) := by
    rw [hM]
    have hv' : (1 : ℝ) - Ω ≠ 0 := hv.ne'
    have hΩ' : Ω ≠ 0 := hΩpos.ne'
    field_simp
    ring
  have hMpos : (0 : ℝ) < 1 + ε * Ω / (1 - Ω) := by
    have hnn : (0 : ℝ) ≤ ε * Ω / (1 - Ω) :=
      div_nonneg (mul_nonneg hε hΩnn) hv.le
    linarith
  have hT : 1 + τ = (1 + ρ * D / Rw) / (1 + ε * Ω / (1 - Ω)) := by
    rw [hK]
    have hM' : (1 : ℝ) + ε * Ω / (1 - Ω) ≠ 0 := hMpos.ne'
    field_simp
  refine ⟨hE, hT, fun hρpos => ?_⟩
  have hKpos : (0 : ℝ) < 1 + ρ * D / Rw := by
    have hpos : (0 : ℝ) < ρ * D / Rw := div_pos (mul_pos hρpos hD) hRwpos
    linarith
  have hA : (0 : ℝ) < (1 - Ω) / Ω := div_pos hv hΩpos
  have hAnti : StrictAntiOn
      (fun t : ℝ => (1 - Ω) / Ω * ((1 + ρ * D / Rw) / (1 + t) - 1))
      (Set.Ioi (-1)) := by
    intro a ha b hb hab
    simp only [Set.mem_Ioi] at ha hb
    have ha1 : (0 : ℝ) < 1 + a := by linarith
    have h2 : (1 + ρ * D / Rw) / (1 + b) < (1 + ρ * D / Rw) / (1 + a) :=
      div_lt_div_of_pos_left hKpos ha1 (by linarith)
    have h3 : (1 + ρ * D / Rw) / (1 + b) - 1
        < (1 + ρ * D / Rw) / (1 + a) - 1 := by
      linarith
    exact mul_lt_mul_of_pos_left h3 hA
  have hclosedτ : τ = 0 → ε = (1 - Ω) * ρ * D / (Ω * Rw) := by
    intro hτ0
    rw [hE, hτ0, add_zero, div_one, add_sub_cancel_left, div_mul_div_comm]
    ring
  have hclosedε : ε = 0 → τ = ρ * D / Rw := by
    intro hε0
    have key0 := key
    rw [hε0, zero_mul, zero_div, add_zero, mul_one] at key0
    linarith
  have hadm : ε ≤ 1 ↔ (1 - Ω) * (1 + ρ * D / Rw) ≤ 1 + τ := by
    rw [hE, mul_comm ((1 - Ω) / Ω), ← le_div_iff₀ hA, sub_le_iff_le_add]
    have hAinv : (1 : ℝ) / ((1 - Ω) / Ω) + 1 = 1 / (1 - Ω) := by
      have hv' : (1 : ℝ) - Ω ≠ 0 := hv.ne'
      have hΩ' : Ω ≠ 0 := hΩpos.ne'
      field_simp
      ring
    rw [hAinv, div_le_div_iff₀ hu hv, one_mul, mul_comm (1 + ρ * D / Rw) (1 - Ω)]
  have hdec : (1 + τ < 1 + ρ * D / Rw) → StrictAntiOn
      (fun ω : ℝ => (1 - ω) / ω * ((1 + ρ * D / Rw) / (1 + τ) - 1))
      (Set.Ioo 0 1) := by
    intro hKτ
    have hC : (0 : ℝ) < (1 + ρ * D / Rw) / (1 + τ) - 1 := by
      have h1 : (1 : ℝ) < (1 + ρ * D / Rw) / (1 + τ) := by
        rw [lt_div_iff₀ hu, one_mul]
        exact hKτ
      linarith
    intro a ha b hb hab
    simp only [Set.mem_Ioo] at ha hb
    obtain ⟨ha0, -⟩ := ha
    obtain ⟨hb0, -⟩ := hb
    have h : (1 - b) / b < (1 - a) / a := by
      rw [div_lt_div_iff₀ hb0 ha0]
      linarith [hab]
    exact mul_lt_mul_of_pos_right h hC
  exact ⟨hAnti, hclosedτ, hclosedε, hadm, hdec⟩

end Domains.Biology.Epidemiology.GrowthAdvantageDecomposition
