/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Non-paralyzable dead-time correction

For a dead time `τ > 0`, the recorded rate `m n = n / (1 + n * τ)` of a non-paralyzable counter
is strictly increasing in the true rate `n ≥ 0`, vanishes at `n = 0`, stays below `1 / τ` and
tends to `1 / τ` as `n → ∞`. It maps `[0, ∞)` bijectively onto `[0, 1 / τ)`, with inverse
`r ↦ r / (1 - r * τ)` there, and for `n > 0` the fraction of events lost is
`(n - m n) / n = n * τ / (1 + n * τ) = m n * τ`.

## Main results

- `WantedExt.Physics.nonParalyzable_deadTime`: these properties of the recorded rate.
-/

open Filter Topology Set

namespace WantedExt.Physics

/-- Let `τ > 0` be the dead time that follows every recorded event, and let the recorded rate of a
steady Poisson stream of true rate `n ≥ 0` be `m n = n / (1 + n * τ)`, where events arriving during
a dead interval are lost and do not extend it. Rates and `1 / τ` have the same unit (counts per
unit time). Then:

1. `m` is strictly increasing on `[0, ∞)`, `m 0 = 0`, `m n < 1 / τ` for every `n ≥ 0`, and `m n`
   tends to `1 / τ` as `n → ∞`;
2. `m` maps `[0, ∞)` bijectively onto `[0, 1 / τ)`, the true rate is recovered from the recorded
   rate by `n = m n / (1 - m n * τ)`, and for every `0 ≤ r < 1 / τ` the rate `r / (1 - r * τ)` is
   nonnegative with recorded rate `r`;
3. for `n > 0` the fraction of events lost is `(n - m n) / n = n * τ / (1 + n * τ)`, which equals
   the fraction `m n * τ` of the time that the counter is dead.

Source: Y. Chen and M. Mecklenburg, *An Improved Paralyzable Detector Model*, arXiv:2603.23540v2
(2026), Eq. (1) and the discussion of the non-paralyzable model. -/
public theorem nonParalyzable_deadTime {τ : ℝ} (hτ : 0 < τ) :
    let m : ℝ → ℝ := fun n => n / (1 + n * τ)
    (StrictMonoOn m (Ici 0) ∧ m 0 = 0 ∧ (∀ n ∈ Ici (0 : ℝ), m n < 1 / τ) ∧
      Tendsto m atTop (𝓝 (1 / τ))) ∧
    (BijOn m (Ici 0) (Ico 0 (1 / τ)) ∧ (∀ n ∈ Ici (0 : ℝ), n = m n / (1 - m n * τ)) ∧
      ∀ r ∈ Ico (0 : ℝ) (1 / τ), 0 ≤ r / (1 - r * τ) ∧ m (r / (1 - r * τ)) = r) ∧
    ∀ n : ℝ, 0 < n → (n - m n) / n = n * τ / (1 + n * τ) ∧ n * τ / (1 + n * τ) = m n * τ := by
  intro m
  have hden (n : ℝ) (hn : n ∈ Ici (0 : ℝ)) : 0 < 1 + n * τ := by
    have := mul_nonneg (mem_Ici.mp hn) hτ.le
    linarith
  have hmono : StrictMonoOn m (Ici 0) := by
    intro a ha b hb hab
    simp only [m]
    rw [div_lt_div_iff₀ (hden a ha) (hden b hb)]
    linarith
  have hlt (n : ℝ) (hn : n ∈ Ici (0 : ℝ)) : m n < 1 / τ := by
    simp only [m]
    rw [div_lt_div_iff₀ (hden n hn) hτ]
    linarith
  have hinv (r : ℝ) (hr : r ∈ Ico (0 : ℝ) (1 / τ)) :
      0 ≤ r / (1 - r * τ) ∧ m (r / (1 - r * τ)) = r := by
    have hpos : 0 < 1 - r * τ := by
      have := (lt_div_iff₀ hτ).mp hr.2
      linarith
    refine ⟨div_nonneg hr.1 hpos.le, ?_⟩
    simp only [m]
    field_simp
    ring
  have htend : Tendsto m atTop (𝓝 (1 / τ)) := by
    have h := (tendsto_inv_atTop_zero.add_const τ).inv₀ (by simpa using hτ.ne')
    rw [zero_add, ← one_div] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [m]
    field_simp
  have hbij : BijOn m (Ici 0) (Ico 0 (1 / τ)) :=
    ⟨fun n hn => ⟨div_nonneg hn (hden n hn).le, hlt n hn⟩, hmono.injOn,
      fun r hr => ⟨r / (1 - r * τ), (hinv r hr).1, (hinv r hr).2⟩⟩
  have hrec (n : ℝ) (hn : n ∈ Ici (0 : ℝ)) : n = m n / (1 - m n * τ) := by
    have := hden n hn
    simp only [m]
    field_simp
    ring
  have hloss (n : ℝ) (hn : 0 < n) :
      (n - m n) / n = n * τ / (1 + n * τ) ∧ n * τ / (1 + n * τ) = m n * τ := by
    have := hden n hn.le
    simp only [m]
    constructor
    · field_simp
      ring
    · ring
  exact ⟨⟨hmono, by simp [m], hlt, htend⟩, ⟨hbij, hrec, hinv⟩, hloss⟩

end WantedExt.Physics
