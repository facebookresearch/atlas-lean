/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.StructuredPersistence

/-! # Tests for structured populations in random environments -/

namespace Domains.Biology.PopulationDynamics.StructuredPersistence

open MeasureTheory
open scoped Matrix NNReal

variable {m : ℕ} {n : Fin m → ℕ} {E : Type*}

-- The second factor sees both the next environment and the updated community.
example (A : Projection E n) (ω : ℤ → E) (x : State n) (i : Fin m) :
    ((skew A)^[2] (ω, x)).2 i =
      x i ᵥ* (A (ω 0) x i * A (ω 1) (fun j => x j ᵥ* A (ω 0) x j) i) := by
  rw [iterate_snd_eq_vecMul]
  simp [projectionProduct, skew]

-- The first occupation measure puts all its mass on the first update, not on the start.
example [MeasurableSpace E] [MeasurableSingletonClass E] (A : Projection E n)
    (z : (ℤ → E) × State n) (f : State n → ℝ) :
    (∫ y, f y.2 ∂empiricalMeasure (skew A) (skew A z) 0) = f (skew A z).2 := by
  rw [integral_empiricalMeasure_eq_birkhoffaverage, zero_add, birkhoffAverage_one_apply]

-- An empty stage is not an absent species; the threshold includes equality.
example (a : ℝ≥0) :
    (fun _ : Fin 1 => ![0, a]) ∈ nearExtinction (n := fun _ => 2) a := by
  exact ⟨0, by simp [Fin.sum_univ_two]⟩

example (a : ℝ≥0) (ha : 0 < a) :
    (fun _ : Fin 1 => ![0, a]) ∉ nearExtinction (n := fun _ => 2) 0 := by
  rintro ⟨i, hi⟩
  exact ha.not_ge (by simpa [Fin.sum_univ_two] using hi)

-- With only pupae present, the adult shock multiplies the entire incoming population.
example (κel κea κpa μl μa b : ℝ) (ω : ℤ → (Fin 3 → ℝ) × ℝ) (p : ℝ≥0) :
    (skew (lpaProjection κel κea κpa μl μa b) (ω, fun _ => ![0, p, 0])).2 0 2 =
      p * (Real.exp ((ω 0).1 2)).toNNReal := by
  simp [skew, lpaProjection, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]

end Domains.Biology.PopulationDynamics.StructuredPersistence
