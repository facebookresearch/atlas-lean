/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.RandomProjectionInnerProduct
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic

/-!
# Tests for the variance of an inner product of random projections

* One coordinate, with entries any four of which are independent: the variance is
  `(κ - 1) u² v² / M`, so it vanishes for random signs.
* Two coordinates, one row and independent random signs, built as the coordinates of a product
  of fair coins: for `u = (1, 1)`, `‖Au‖²` takes only the values `0` and `4`, its mean is `2` and
  its variance is `4 = 2 · 4 - 2 · 2`.
-/

namespace MathlibExtTest.Probability.RandomProjectionInnerProduct

open MeasureTheory ProbabilityTheory ProbabilityTheory.RandomProjection
  MathlibExt.Probability.Streaming.AMS

section OneCoordinate

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {M : ℕ}

example (hM : 0 < M) {A : Fin M × Unit → Ω → ℝ} {κ : ℝ} (hmeas : ∀ p, Measurable (A p))
    (hind : FourWiseIndependent A μ) (h4 : ∀ p, MemLp (A p) 4 μ) (h1 : ∀ p, ∫ ω, A p ω ∂μ = 0)
    (h2 : ∀ p, ∫ ω, A p ω ^ 2 ∂μ = 1) (hκ : ∀ p, ∫ ω, A p ω ^ 4 ∂μ = κ) (u v : Unit → ℝ) :
    Var[fun ω => project A u ω ⬝ᵥ project A v ω; μ] = (κ - 1) * u () ^ 2 * v () ^ 2 / M := by
  rw [(mean_variance_dotProduct_project hM hmeas hind h4 h1 h2 hκ u v).2.1]
  simp [dotProduct]
  ring

end OneCoordinate

section RandomSigns

/-- A fair coin. -/
noncomputable def coin : Measure Bool :=
  (1 / 2 : ENNReal) • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure coin :=
  ⟨by simpa [coin, ← two_mul] using ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top⟩

/-- The sign `±1` of a coin. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

theorem integral_coin (f : Bool → ℝ) : ∫ b, f b ∂coin = (f true + f false) / 2 := by
  rw [coin, integral_smul_measure, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_dirac, integral_dirac]
  simp
  ring

/-- Two independent random signs in one row, as the coordinates of a product of coins. -/
def signs (p : Fin 1 × Fin 2) (ω : Fin 1 × Fin 2 → Bool) : ℝ := sign (ω p)

theorem measurable_signs (p : Fin 1 × Fin 2) : Measurable (signs p) :=
  (Measurable.of_discrete (f := sign)).comp (measurable_pi_apply p)

theorem integral_signs_pow (p : Fin 1 × Fin 2) (k : ℕ) :
    ∫ ω, signs p ω ^ k ∂Measure.pi (fun _ => coin) = (1 + (-1) ^ k) / 2 := by
  have h := integral_comp_eval (μ := fun _ : Fin 1 × Fin 2 => coin) (i := p)
    (f := fun b => sign b ^ k) Measurable.of_discrete.aestronglyMeasurable
  rw [integral_coin] at h
  simpa [signs, sign] using h

theorem facts :
    ∫ ω, project signs ![1, 1] ω ⬝ᵥ project signs ![1, 1] ω ∂Measure.pi (fun _ => coin) = 2 ∧
      Var[fun ω => project signs ![1, 1] ω ⬝ᵥ project signs ![1, 1] ω;
        Measure.pi (fun _ => coin)] = 4 := by
  have h := mean_variance_dotProduct_project (μ := Measure.pi (fun _ => coin)) (κ := 1)
    Nat.one_pos measurable_signs
    (iIndepFun_pi fun _ => Measurable.of_discrete.aemeasurable).fourWiseIndependent
    (fun p => MemLp.of_bound (measurable_signs p).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by unfold signs sign; split_ifs <;> simp))
    (fun p => by simpa using integral_signs_pow p 1)
    (fun p => by simpa using integral_signs_pow p 2)
    (fun p => by norm_num [integral_signs_pow p 4]) ![1, 1] ![1, 1]
  refine ⟨?_, ?_⟩
  · rw [h.1]
    simp [dotProduct, Fin.sum_univ_two]
    norm_num
  · rw [h.2.2.1]
    simp [dotProduct, Fin.sum_univ_two]
    norm_num

example (ω : Fin 1 × Fin 2 → Bool) :
    project signs ![1, 1] ω ⬝ᵥ project signs ![1, 1] ω = 0 ∨
      project signs ![1, 1] ω ⬝ᵥ project signs ![1, 1] ω = 4 := by
  simp only [project, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, signs, sign, Nat.cast_one,
    Real.sqrt_one, div_one, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
  cases ω (0, 0) <;> cases ω (0, 1) <;> norm_num

end RandomSigns

end MathlibExtTest.Probability.RandomProjectionInnerProduct
