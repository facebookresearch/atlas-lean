/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.NNReal.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Displacement under a change of load

Comparing two free floating equilibria of one rigid watertight hull in still water of uniform
density `ρ > 0` under uniform gravity `g > 0`.

## Main results

- `WantedExt.Physics.displacement_change_between_loadings`: cancels `g`, expresses the signed
  volume change as `(M₁ - M₀) / ρ`, and records the added-load and equal-mass special cases.

## References

- [W. Moebs, S. J. Ling and J. Sanny, *University Physics Volume 1* (OpenStax, 2016, §14.4,
  Fig. 14.21 and the submerged-fraction calculation preceding Fig. 14.22)][moebs2016up1], for
  the buoyancy law, single-state balance and qualitative comparison.
-/

@[expose] public section

open scoped NNReal

namespace WantedExt.Physics

private lemma mass_eq_of_buoyancy_balance {ρ g M : ℝ} {V : ℝ≥0} (hg : 0 < g)
    (h : ρ * g * (V : ℝ) - M * g = 0) : ρ * (V : ℝ) = M := by
  have hfac : (ρ * (V : ℝ) - M) * g = 0 := by
    calc (ρ * (V : ℝ) - M) * g = ρ * g * (V : ℝ) - M * g := by ring
      _ = 0 := h
  have hzero : ρ * (V : ℝ) - M = 0 := (mul_eq_zero.mp hfac).resolve_right hg.ne'
  linarith

/-- Compare two free floating equilibria of one rigid watertight hull in still water of
uniform density `ρ > 0` under uniform gravity of magnitude `g > 0`. In each state the only
vertical forces are hydrostatic buoyancy and weight, so `ρ g V - M g = 0`. The total masses
`M₀` and `M₁` are positive as a physical condition, though cancellation does not need their
positivity. Each nonnegative `V` is the submerged exterior volume at that state's orientation
and waterline, not necessarily at a common draft.

Then `ρ V₀ = M₀` and `ρ V₁ = M₁`. With the hull unchanged, the signed change in load is
`M₁ - M₀`, and the signed change in volume is `(M₁ - M₀) / ρ`. Adding `m > 0` increases the
volume by `m / ρ`; moving a load without changing total mass preserves the volume.

The source gives the buoyancy law, single-state balance and qualitative comparison; the exact
signed comparison and its corollaries are derived here.

Source: [W. Moebs, S. J. Ling and J. Sanny, *University Physics Volume 1*
(§14.4, Fig. 14.21 and the submerged-fraction calculation preceding Fig. 14.22)][moebs2016up1]. -/
public theorem displacement_change_between_loadings {ρ g M₀ M₁ : ℝ} {V₀ V₁ : ℝ≥0}
    (hρ : 0 < ρ) (hg : 0 < g) (_hM₀ : 0 < M₀) (_hM₁ : 0 < M₁)
    (h₀ : ρ * g * (V₀ : ℝ) - M₀ * g = 0) (h₁ : ρ * g * (V₁ : ℝ) - M₁ * g = 0) :
    ρ * (V₀ : ℝ) = M₀ ∧ ρ * (V₁ : ℝ) = M₁ ∧
    (V₁ : ℝ) - (V₀ : ℝ) = (M₁ - M₀) / ρ ∧
    (∀ m : ℝ, 0 < m → M₁ = M₀ + m →
      (V₁ : ℝ) - (V₀ : ℝ) = m / ρ ∧ V₀ < V₁) ∧
    (M₁ = M₀ → V₁ = V₀) := by
  have hV₀ : ρ * (V₀ : ℝ) = M₀ := mass_eq_of_buoyancy_balance hg h₀
  have hV₁ : ρ * (V₁ : ℝ) = M₁ := mass_eq_of_buoyancy_balance hg h₁
  have hdiff : (V₁ : ℝ) - (V₀ : ℝ) = (M₁ - M₀) / ρ := by
    field_simp [hρ.ne']
    linarith
  refine ⟨hV₀, hV₁, hdiff, ?_, ?_⟩
  · intro m hm hM
    have hstep : (V₁ : ℝ) - (V₀ : ℝ) = m / ρ := by
      rw [hdiff, hM]
      ring
    refine ⟨hstep, ?_⟩
    exact NNReal.coe_lt_coe.mp (by
      have hpos : 0 < m / ρ := div_pos hm hρ
      linarith)
  · intro hM
    apply NNReal.coe_injective
    have hzero : (V₁ : ℝ) - (V₀ : ℝ) = 0 := by
      rw [hdiff, hM]
      simp
    linarith

end WantedExt.Physics
