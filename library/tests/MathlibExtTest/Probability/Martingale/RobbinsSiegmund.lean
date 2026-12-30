/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Martingale.RobbinsSiegmund

/-!
# Tests for the Robbins–Siegmund theorem

* With `a = b = c = 0`, an almost surely nonnegative supermartingale converges almost surely.
* On a one-point probability space the theorem becomes its deterministic form: a nonnegative
  sequence with `v (n + 1) ≤ (1 + a n) v n + b n - c n`, for summable `a`, `b` and nonnegative `c`,
  converges, and `c` is summable.
-/

namespace MathlibExtTest.Probability.Martingale.RobbinsSiegmund

open MeasureTheory Filter Topology

-- Test section: an almost surely nonnegative supermartingale converges almost surely.
example {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {V : ℕ → Ω → ℝ} (hV : Supermartingale V ℱ μ)
    (hV0 : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ V n ω) :
    ∀ᵐ ω ∂μ, ∃ L, Tendsto (fun n => V n ω) atTop (𝓝 L) := by
  have h := ae_exists_tendsto_and_summable_of_condExp_le (c := fun _ _ => 0) (a := 0) (b := 0)
    hV.stronglyAdapted (fun _ => stronglyMeasurable_const) hV.integrable hV0
    (fun _ => ae_of_all _ fun _ => le_rfl) summable_zero summable_zero fun n => by
      filter_upwards [hV.condExp_ae_le (Nat.le_succ n)] with ω hω
      simpa using hω
  filter_upwards [h] with ω hω using hω.1

-- Test section: the deterministic form, on a one-point probability space.
example {v c a b : ℕ → ℝ} (hv0 : ∀ n, 0 ≤ v n) (hc0 : ∀ n, 0 ≤ c n) (ha : Summable a)
    (hb : Summable b)
    (h : ∀ n, v (n + 1) ≤ (1 + a n) * v n + b n - c n) :
    (∃ L, Tendsto v atTop (𝓝 L)) ∧ Summable c := by
  let μ : Measure Unit := Measure.dirac ()
  let ℱ : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ ⊤ le_rfl
  have hsm : ∀ (n : ℕ) (f : Unit → ℝ), StronglyMeasurable[ℱ n] f := fun _ f =>
    (measurable_of_countable f).stronglyMeasurable
  have hint : ∀ f : Unit → ℝ, Integrable f μ := fun f => Integrable.of_finite
  have key := ae_exists_tendsto_and_summable_of_condExp_le (μ := μ) (ℱ := ℱ)
    (V := fun n _ => v n) (c := fun n _ => c n) (fun n => hsm n _) (fun n => hsm n _)
    (fun _ => hint _) (fun n => ae_of_all _ fun _ => hv0 n) (fun n => ae_of_all _ fun _ => hc0 n)
    ha hb fun n => by
      rw [condExp_of_stronglyMeasurable (ℱ.le n) (hsm n _) (hint _)]
      exact ae_of_all _ fun _ => h n
  obtain ⟨⟨L, hL⟩, hcs⟩ := (ae_dirac_iff MeasurableSpace.measurableSet_top).1 key
  exact ⟨⟨L, hL⟩, hcs⟩

end MathlibExtTest.Probability.Martingale.RobbinsSiegmund
