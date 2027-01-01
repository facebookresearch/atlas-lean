/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.FeynmanKacTwoLevelSelection
import Mathlib.NumberTheory.Real.Irrational

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set TwoLevelSelection
open scoped NNReal ENNReal

-- Zero tilt leaves `P.map (X t)` unchanged; this is the marginal law when `X t` is measurable.
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → unitInterval) (t : ℝ≥0) :
    selectedLaw P (fun _ => 0) X t = P.map (X t) := by
  have h : pathPotential (fun _ => 0) X t = fun _ => 0 := by
    funext a
    simp [pathPotential]
  rw [selectedLaw, h, tilted_const]

-- A terminal clock test can miss an earlier crossing if the accumulated hazard can fall:
-- H(s) = s(2-s) is zero at time two but reaches one at time one.
example : let H := fun s : ℝ≥0 => (s : ℝ) * (2 - s)
    H 2 < 1 / 2 ∧ ¬ ∀ s ≤ (2 : ℝ≥0), H s < 1 / 2 := by
  dsimp only
  constructor
  · norm_num
  · intro h
    have hmid := h 1 (by norm_num)
    norm_num at hmid

-- Fixation suppresses the diffusion generator at either endpoint.
example (ω σ : ℝ) (f : ℝ → ℝ) : withinGenerator ω σ f 0 = 0 ∧ withinGenerator ω σ f 1 = 0 := by
  simp [withinGenerator, MathlibExt.Biology.PopulationGenetics.Diffusion.generator]

-- At time zero no boundary mass has yet been lost, also for two unequal death rates.
example (p a b : ℝ) : boundaryZeroShare p a b 0 = p := by simp [boundaryZeroShare]

-- A bounded measurable fitness can vanish on every particle grid yet distinguish two
-- atoms of a limiting law. For equal masses at 0 and irrational a, with observable x,
-- the covariance with the irrationality indicator is a/4 instead of zero.
open Classical in
example {a : ℝ} (ha : Irrational a) :
    let r : ℝ → ℝ := fun x => if Irrational x then 1 else 0
    (∀ i n : ℕ, r ((i : ℝ) / n) = 0) ∧
      (r 0 * 0 + r a * a) / 2 - ((0 + a) / 2) * ((r 0 + r a) / 2) = a / 4 := by
  dsimp only
  constructor
  · intro i n
    have hq : ¬ Irrational ((i : ℝ) / n) := by
      simpa only [Rat.cast_div, Rat.cast_natCast] using ((i : ℚ) / n).not_irrational
    simp [hq]
  · simp only [not_irrational_zero, ite_false, ha, ite_true, zero_mul, one_mul, zero_add]
    ring

-- The discrepancy affects the forward equation, not just two evaluations of the fitness.
-- A single limit curve cannot solve both equations from the half-and-half initial law.
open Classical in
example (a : unitInterval) (ha : Irrational (a : ℝ)) (ω σ : ℝ)
    (ν₀ : ProbabilityMeasure unitInterval) (ν : ℝ≥0 → ProbabilityMeasure unitInterval)
    (hμ : (ν₀ : Measure unitInterval) = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac a)) :
    ¬ (SolvesSelectionEquation ω σ 1 (fun _ => 0) ν₀ ν ∧
      SolvesSelectionEquation ω σ 1 (fun x => if Irrational (x : ℝ) then 1 else 0) ν₀ ν) := by
  rintro ⟨hzero, hirr⟩
  have avg (f : unitInterval → ℝ) : (∫ x, f x ∂(ν 0 : Measure unitInterval)) =
      (f 0 + f a) / 2 := by
    rw [hzero.1, hμ, integral_smul_measure, integral_add_measure (integrable_dirac (by finiteness))
      (integrable_dirac (by finiteness)), integral_dirac, integral_dirac]
    norm_num [smul_eq_mul, div_eq_mul_inv, mul_comm]
  have A := hzero.2 id contDiffOn_id 0
  have B := hirr.2 id contDiffOn_id 0
  have eqn := (A.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (B.derivWithin (uniqueDiffWithinAt_Ici 0))
  dsimp only at eqn
  simp only [avg] at eqn
  simp [ha] at eqn
  exact ha.ne_zero (by linarith)
