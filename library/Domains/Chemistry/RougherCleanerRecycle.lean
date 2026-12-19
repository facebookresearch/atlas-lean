/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Domains.Chemistry.ProcessBalances.ScalarRecyclePurgeBypass


/-!
# Rougher–cleaner circuit with cleaner-tail recycle

For a positive fresh valuable-material feed, the rougher sends a fraction `r₁` of
its feed to the cleaner, which sends a fraction `r₂` to final concentrate and
returns its tails to the rougher feed. The recycle gain is `r₁ * (1 - r₂)`: below
unit gain the steady rougher flow is uniquely `f₀ / (1 - gain)` and the overall
recovery lies in `[0, 1]`; at unit gain no steady flow exists. The scalar balance
is an instance of the recycle equation in
`Domains.Chemistry.ProcessBalances.scalar_recycle_purge_bypass`.

## Main results

* `Domains.Chemistry.rougher_cleaner_recycle`: steady-flow balance form, unique
  closed-form flow with recovery in `[0, 1]` below unit gain, and no steady flow
  at unit gain.

Source: University of Alaska Fairbanks, *AMIT 135: Mill Operations*,
[Lesson 2, “Circuit Mass Balancing”](https://millops.community.uaf.edu/amit-135/amit-135-lesson-2/),
“Two-Product Formula” and “Component Recovery”, for the component balance and recovery
definition. The lesson does not state the recycle closed forms or the unit-gain conclusion.
-/

namespace Domains.Chemistry

/-- **Positive fresh feed gives one steady flow below unit gain and none at unit gain.**

Let the fresh valuable-material feed `f₀` be positive. The rougher sends the fraction
`r₁ ∈ [0, 1]` of its valuable-material feed to the cleaner, which sends the fraction
`r₂ ∈ [0, 1]` to final concentrate and returns its tails to the rougher feed.
The cleaner feed is `r₁ * f`, the concentrate is `r₂ * (r₁ * f)`, and the return is
`(1 - r₂) * (r₁ * f)`. Thus the rougher balance is `f = f₀ + returned f`, with
recycle gain `r₁ * (1 - r₂)`.

When the gain is less than one, the unique real steady rougher flow is
`f₀ / (1 - gain)` and is positive. Concentrate flow divided by fresh valuable feed
is `r₁ * r₂ / (1 - r₁ * (1 - r₂))`, which lies in `[0, 1]`.
When `r₁ = 1` and `r₂ = 0`, the gain is one and there is no real steady-flow solution.
The scalar balance is an instance of
`Domains.Chemistry.ProcessBalances.scalar_recycle_purge_bypass`.

These fractions concern valuable material only; they do not determine gangue flows
or product grades, and flotation kinetics are outside this result.

Source: University of Alaska Fairbanks, *AMIT 135: Mill Operations*,
[Lesson 2, “Circuit Mass Balancing”](https://millops.community.uaf.edu/amit-135/amit-135-lesson-2/),
“Two-Product Formula” and “Component Recovery”, for the component balance and recovery
definition. The lesson does not state the recycle closed forms or the unit-gain conclusion. -/
public theorem rougher_cleaner_recycle (f₀ r₁ r₂ : ℝ) (hf₀ : 0 < f₀)
    (hr₁ : 0 ≤ r₁) (hr₁_le : r₁ ≤ 1) (hr₂ : 0 ≤ r₂) (hr₂_le : r₂ ≤ 1) :
    let cleanerFeed : ℝ → ℝ := fun f => r₁ * f
    let concentrate : ℝ → ℝ := fun f => r₂ * cleanerFeed f
    let returned : ℝ → ℝ := fun f => (1 - r₂) * cleanerFeed f
    let gain : ℝ := r₁ * (1 - r₂)
    let steady : ℝ → Prop := fun f => f = f₀ + returned f
    let recovery : ℝ := r₁ * r₂ / (1 - gain)
    (∀ f : ℝ, steady f ↔ f = f₀ + gain * f) ∧
    (gain < 1 →
      0 < 1 - gain ∧
      (∃! f : ℝ, steady f) ∧
      (∀ f : ℝ, steady f ↔ f = f₀ / (1 - gain)) ∧
      (∀ f : ℝ, steady f → 0 < f ∧ concentrate f / f₀ = recovery) ∧
      0 ≤ recovery ∧ recovery ≤ 1) ∧
    (r₁ = 1 → r₂ = 0 → gain = 1 ∧ ¬ ∃ f : ℝ, steady f) := by
  obtain ⟨hrecycle, hunit, _, _⟩ :=
    Domains.Chemistry.ProcessBalances.scalar_recycle_purge_bypass.{0}
  have hgain : 0 ≤ r₁ * (1 - r₂) := mul_nonneg hr₁ (sub_nonneg.mpr hr₂_le)
  have hret : ∀ f : ℝ, (1 - r₂) * (r₁ * f) = r₁ * (1 - r₂) * f := fun f => by ring
  have hsteady : ∀ f : ℝ, (f = f₀ + (1 - r₂) * (r₁ * f)) ↔
      f = f₀ + r₁ * (1 - r₂) * f := fun f => by rw [hret f]
  have hmain : r₁ * (1 - r₂) < 1 →
      0 < 1 - r₁ * (1 - r₂) ∧
      (∃! f : ℝ, f = f₀ + (1 - r₂) * (r₁ * f)) ∧
      (∀ f : ℝ, (f = f₀ + (1 - r₂) * (r₁ * f)) ↔ f = f₀ / (1 - r₁ * (1 - r₂))) ∧
      (∀ f : ℝ, (f = f₀ + (1 - r₂) * (r₁ * f)) →
        0 < f ∧ r₂ * (r₁ * f) / f₀ = r₁ * r₂ / (1 - r₁ * (1 - r₂))) ∧
      0 ≤ r₁ * r₂ / (1 - r₁ * (1 - r₂)) ∧ r₁ * r₂ / (1 - r₁ * (1 - r₂)) ≤ 1 := by
    intro hgain1
    have hpos : 0 < 1 - r₁ * (1 - r₂) := sub_pos.mpr hgain1
    have hclosed : ∀ f : ℝ, (f = f₀ + (1 - r₂) * (r₁ * f)) ↔
        f = f₀ / (1 - r₁ * (1 - r₂)) :=
      fun f => (hsteady f).trans (hrecycle f₀ (r₁ * (1 - r₂)) f hf₀.le hgain hgain1)
    have hconc : ∀ f : ℝ, (f = f₀ + (1 - r₂) * (r₁ * f)) →
        0 < f ∧ r₂ * (r₁ * f) / f₀ = r₁ * r₂ / (1 - r₁ * (1 - r₂)) := by
      intro f hf
      have hf' : f = f₀ / (1 - r₁ * (1 - r₂)) := (hclosed f).mp hf
      have hfpos : 0 < f := by rw [hf']; exact div_pos hf₀ hpos
      have hD : (1 - r₁ * (1 - r₂)) ≠ 0 := ne_of_gt hpos
      have hf₀ne : f₀ ≠ 0 := ne_of_gt hf₀
      refine ⟨hfpos, ?_⟩
      rw [hf']
      field_simp
    have hrec0 : 0 ≤ r₁ * r₂ / (1 - r₁ * (1 - r₂)) :=
      div_nonneg (mul_nonneg hr₁ hr₂) hpos.le
    have hrec1 : r₁ * r₂ / (1 - r₁ * (1 - r₂)) ≤ 1 := by
      rw [div_le_one hpos]
      have h1 : (0:ℝ) ≤ 1 - r₁ := sub_nonneg.mpr hr₁_le
      linear_combination h1
    exact ⟨hpos, ⟨f₀ / (1 - r₁ * (1 - r₂)), (hclosed _).mpr rfl,
      fun y hy => (hclosed y).mp hy⟩, hclosed, hconc, hrec0, hrec1⟩
  have hunitcase : r₁ = 1 → r₂ = 0 → r₁ * (1 - r₂) = 1 ∧
      ¬ ∃ f : ℝ, f = f₀ + (1 - r₂) * (r₁ * f) := by
    intro h1 h2
    have hg1 : r₁ * (1 - r₂) = 1 := by rw [h1, h2]; ring
    refine ⟨hg1, ?_⟩
    rintro ⟨f, hf⟩
    rw [hsteady f, hg1] at hf
    exact (ne_of_gt hf₀) ((hunit f₀ f).mp hf)
  exact ⟨hsteady, hmain, hunitcase⟩

end Domains.Chemistry
