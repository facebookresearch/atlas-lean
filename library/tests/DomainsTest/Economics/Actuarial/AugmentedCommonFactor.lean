/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Actuarial.AugmentedCommonFactor
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Gaussian.Real
/-! Tests for the augmented common factor model. -/

namespace Domains.Economics.Actuarial.AugmentedCommonFactor.Tests

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {ι : Type*} {w T : ℕ}

-- Every age–year matrix has a first singular component, so the fitting conditions can be met.
example (M : Matrix (Fin (w + 1)) (Fin (T + 1)) ℝ) : ∃ b k, IsFirstSingularComponent M b k := by
  obtain ⟨U, V, σ, hσ, hanti, hzero, hM⟩ := M.exists_orthogonalGroup_rectangularDiagonal_antitone
  exact ⟨fun x => σ 0 * (U : Matrix (Fin (w + 1)) (Fin (w + 1)) ℝ) x 0,
    fun t => (V : Matrix (Fin (T + 1)) (Fin (T + 1)) ℝ) t 0,
    U, V, σ, hσ, hanti, hzero, hM, fun _ _ => rfl⟩

-- `a(x, i)` is the time average (4) of the log death rates.
example (L : Fin (w + 1) → Fin (T + 1) → ℝ) (x : Fin (w + 1)) :
    𝔼 t, L x t = (∑ t, L x t) / (T + 1) := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  push_cast
  ring

-- The model (6) with its error: log death rates are the time average, the common factor, the
-- specific factor and the remainder.
example (m : Fin (w + 1) → Fin (T + 1) → ℝ) (B b : Fin (w + 1) → ℝ) (K k : Fin (T + 1) → ℝ)
    (x : Fin (w + 1)) (t : Fin (T + 1)) :
    let a := 𝔼 s, Real.log (m x s)
    Real.log (m x t) =
      a + B x * K t + b x * k t + (Real.log (m x t) - a - B x * K t - b x * k t) := by
  intro a
  ring

-- The forecast (11) starts from the last observed log death rate.
example (m : ι → Fin (w + 1) → Fin (T + 1) → ℝ) (B : Fin (w + 1) → ℝ)
    (K : Fin (T + 1) → ℝ) (b : ι → Fin (w + 1) → ℝ) (k : ι → Fin (T + 1) → ℝ) (i : ι)
    (x : Fin (w + 1)) :
    forecastLogRate m B K b k (fun _ => K (Fin.last T)) (fun j _ => k j (Fin.last T)) i x T =
      Real.log (m i x (Fin.last T)) := by
  simp [forecastLogRate]

-- At an age where both specific age patterns vanish, the forecast log death rates of two
-- populations keep their last observed difference: the common factor moves them together.
example (m : ι → Fin (w + 1) → Fin (T + 1) → ℝ) (B : Fin (w + 1) → ℝ)
    (K : Fin (T + 1) → ℝ) (b : ι → Fin (w + 1) → ℝ) (k : ι → Fin (T + 1) → ℝ) (K' : ℕ → ℝ)
    (k' : ι → ℕ → ℝ) (i j : ι) (x : Fin (w + 1)) (t : ℕ) (hb : b i x = 0) (hb' : b j x = 0) :
    forecastLogRate m B K b k K' k' i x t - forecastLogRate m B K b k K' k' j x t =
      Real.log (m i x (Fin.last T)) - Real.log (m j x (Fin.last T)) := by
  simp only [forecastLogRate, hb, hb']
  ring

-- The coordinates of the product of standard Gaussian laws are uncorrelated standard Gaussians.
theorem gaussian_coordinates :
    (∀ t, (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1).map (fun ω => ω t) =
      gaussianReal 0 1) ∧
    ∀ s t : ℕ, s ≠ t →
      ∫ ω, ω s * ω t ∂(Measure.infinitePi fun _ : ℕ => gaussianReal 0 1) = 0 := by
  set P := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1
  have hmap : ∀ t, P.map (fun ω => ω t) = gaussianReal 0 1 := fun t =>
    Measure.infinitePi_map_eval _ t
  refine ⟨hmap, fun s t hst => ?_⟩
  have hind : iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) => ω i) P :=
    iIndepFun_infinitePi (X := fun _ (x : ℝ) => x) fun _ => measurable_id
  have hmean : ∀ t, ∫ ω, ω t ∂P = 0 := fun t => by
    have h := integral_map (μ := P) (measurable_pi_apply t).aemeasurable
      (aestronglyMeasurable_id (α := ℝ))
    simp only [id] at h
    rw [← h, hmap t, integral_id_gaussianReal]
  have := (hind.indepFun hst).integral_mul_eq_mul_integral
    (measurable_pi_apply s).aestronglyMeasurable (measurable_pi_apply t).aestronglyMeasurable
  simp only [Pi.mul_apply] at this
  rw [this, hmean s, zero_mul]

-- The model can hold: for any positive death rates and any life-expectancy map, with the
-- group's life expectancy taken from the fitted common factor, constant forecast indices and
-- the random walk without drift.
example (e₀ : (Fin (w + 1) → ℝ) → ℝ) (m : ι → Fin (w + 1) → Fin (T + 1) → ℝ)
    (mG : Fin (w + 1) → Fin (T + 1) → ℝ) (hm : ∀ i x t, 0 < m i x t) (hmG : ∀ x t, 0 < mG x t) :
    ∃ eG B K b k K' k' f,
      IsAugmentedCommonFactorModel e₀ m mG eG B K b k
        (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1) K' k' f := by
  obtain ⟨B, K, hBK⟩ : ∃ B K, IsFirstSingularComponent (centredLogRates mG) B K := by
    obtain ⟨U, V, σ, hσ, hanti, hzero, hM⟩ :=
      (centredLogRates mG).exists_orthogonalGroup_rectangularDiagonal_antitone
    exact ⟨_, _, U, V, σ, hσ, hanti, hzero, hM, fun _ _ => rfl⟩
  have hbk : ∀ i, ∃ bi ki, IsFirstSingularComponent (Matrix.of fun x t =>
      Real.log (m i x t) - (𝔼 s, Real.log (m i x s)) - B x * K t) bi ki :=
    fun i => by
      obtain ⟨U, V, σ, hσ, hanti, hzero, hM⟩ :=
        Matrix.exists_orthogonalGroup_rectangularDiagonal_antitone _ _ (Matrix.of fun x t =>
          Real.log (m i x t) - (𝔼 s, Real.log (m i x s)) - B x * K t)
      exact ⟨_, _, U, V, σ, hσ, hanti, hzero, hM, fun _ _ => rfl⟩
  choose b k hbk using hbk
  obtain ⟨hmap, hunc⟩ := gaussian_coordinates
  refine ⟨fun t => e₀ fun x => Real.exp ((𝔼 s, Real.log (mG x s)) + B x * K t), B, K, b, k,
    fun _ _ => K (Fin.last T), fun i _ _ => k i (Fin.last T),
    fun i x t ω => forecastLogRate m B K b k (fun _ => K (Fin.last T))
      (fun j _ => k j (Fin.last T)) i x t, inferInstance, hm, hmG, ⟨K, hBK⟩, fun _ => rfl, hbk,
    ⟨0, 0, fun t ω => ω t, le_rfl, hmap, hunc, fun _ => rfl, fun _ _ _ => by ring⟩,
    fun i => ⟨0, 1, 0, fun t ω => ω t, Or.inr ⟨rfl, rfl⟩, le_rfl, hmap, hunc, fun _ => rfl,
      fun _ _ _ => by ring⟩, fun _ _ _ _ _ => rfl⟩

end Domains.Economics.Actuarial.AugmentedCommonFactor.Tests
