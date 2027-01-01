/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Robustness.CrownBoundPropagation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# CROWN linear relaxation and backward bound propagation: tests

* CROWN's parameters for an unstable ReLU neuron are the chord of the triangle and a line through
  the origin; the chord meets the ReLU at both ends of the interval.
* The adaptive lower slope is `1` when `u > -l` and `0` otherwise, and it is admissible.
* A network with two affine layers of width `1`, both with weight `1` and bias `0`, and the ReLU
  after the first, with the pre-activation bounds `[-1, 1]` and the output functional `c = 1`: the
  backward propagation gives the lower bound `α x` and the upper bound `x / 2 + 1 / 2`, which
  bound the network `x ↦ max x 0` on `[-1, 1]`.
-/

namespace CSLibExtTest.MachineLearning.Robustness.CrownBoundPropagation

open Cslib.MachineLearning.Robustness Set

/-- CROWN's parameters for an unstable ReLU neuron. -/
example {l u α : ℝ} (hl : l < 0) (hu : 0 < u) (hα : α ∈ Icc (0 : ℝ) 1) :
    (crownReluRelaxation hl hu α hα).lowerSlope = α ∧
      (crownReluRelaxation hl hu α hα).lowerIntercept = 0 ∧
      (crownReluRelaxation hl hu α hα).upperSlope = u / (u - l) ∧
      (crownReluRelaxation hl hu α hα).upperIntercept = -(u * l) / (u - l) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The upper chord meets the ReLU at both ends of `[l, u]`: it is `0` at `l` and `u` at `u`. -/
example {l u α : ℝ} (hl : l < 0) (hu : 0 < u) (hα : α ∈ Icc (0 : ℝ) 1) :
    (crownReluRelaxation hl hu α hα).upperSlope * l +
        (crownReluRelaxation hl hu α hα).upperIntercept = 0 ∧
      (crownReluRelaxation hl hu α hα).upperSlope * u +
        (crownReluRelaxation hl hu α hα).upperIntercept = u := by
  have hD : u - l ≠ 0 := (by linarith : 0 < u - l).ne'
  simp only [crownReluRelaxation]
  constructor <;> field_simp <;> ring

/-- The adaptive lower slope is `1` when `u > -l`. -/
example : crownAdaptiveSlope (-1) 2 (by norm_num) (by norm_num) = 1 := by
  norm_num [crownAdaptiveSlope]

/-- The adaptive lower slope is `0` when `u ≤ -l`. -/
example : crownAdaptiveSlope (-2) 1 (by norm_num) (by norm_num) = 0 := by
  norm_num [crownAdaptiveSlope]

/-- The adaptive lower slope is an admissible lower slope for CROWN's relaxation. -/
example {l u : ℝ} (hl : l < 0) (hu : 0 < u) : crownAdaptiveSlope l u hl hu ∈ Icc (0 : ℝ) 1 := by
  unfold crownAdaptiveSlope
  split_ifs <;> norm_num

/-- The ReLU relaxation on `[-1, 1]` with lower slope `α`, at every hidden neuron. -/
private noncomputable def relaxation (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) (_k : ℕ) (_ : Fin 1) :
    AffineRelaxation (fun z => max z 0) (-1) 1 :=
  crownReluRelaxation (by norm_num) (by norm_num) α hα

/-- The weights of the example network: two affine layers of width `1`, both with weight `1`. -/
private noncomputable def weights : (k : Fin 2) → Matrix (Fin 1) (Fin 1) ℝ := fun _ => !![1]

/-- The lower bound of the network `x ↦ max x 0` with two layers of width `1`. -/
example (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) :
    crownLowerCoeff (d := fun _ => 1) 2 (by norm_num) weights (fun _ => 0)
        (l := fun _ _ => -1) (u := fun _ _ => 1) (relaxation α hα) (fun _ => 1) 0 =
      (fun _ => α, 0) := by
  have h2 : crownLowerCoeff (d := fun _ => 1) 2 (by norm_num) weights (fun _ => 0)
      (l := fun _ _ => -1) (u := fun _ _ => 1) (relaxation α hα) (fun _ => 1) 2 =
      (fun _ => 1, 0) := by
    rw [crownLowerCoeff.eq_1]
    simp only [lt_self_iff_false, ↓reduceDIte]
  have h1 : crownLowerCoeff (d := fun _ => 1) 2 (by norm_num) weights (fun _ => 0)
      (l := fun _ _ => -1) (u := fun _ _ => 1) (relaxation α hα) (fun _ => 1) 1 =
      (fun _ => α, 0) := by
    rw [crownLowerCoeff.eq_1]
    simp only [Nat.one_lt_ofNat, ↓reduceDIte, one_ne_zero, ↓reduceIte, Nat.reduceAdd, h2]
    simp [relaxation, crownReluRelaxation, weights, Matrix.vecMul, dotProduct]
  rw [crownLowerCoeff.eq_1]
  simp only [Nat.ofNat_pos, ↓reduceDIte, ↓reduceIte, zero_add, h1]
  simp [weights, dotProduct]
  exact funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl

/-- The upper bound of the network `x ↦ max x 0` with two layers of width `1`. -/
example (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) :
    crownUpperCoeff (d := fun _ => 1) 2 (by norm_num) weights (fun _ => 0)
        (l := fun _ _ => -1) (u := fun _ _ => 1) (relaxation α hα) (fun _ => 1) 0 =
      (fun _ => 1 / 2, 1 / 2) := by
  have h2 : crownUpperCoeff (d := fun _ => 1) 2 (by norm_num) weights (fun _ => 0)
      (l := fun _ _ => -1) (u := fun _ _ => 1) (relaxation α hα) (fun _ => 1) 2 =
      (fun _ => 1, 0) := by
    rw [crownUpperCoeff.eq_1]
    simp only [lt_self_iff_false, ↓reduceDIte]
  have h1 : crownUpperCoeff (d := fun _ => 1) 2 (by norm_num) weights (fun _ => 0)
      (l := fun _ _ => -1) (u := fun _ _ => 1) (relaxation α hα) (fun _ => 1) 1 =
      (fun _ => 1 / 2, 1 / 2) := by
    rw [crownUpperCoeff.eq_1]
    simp only [Nat.one_lt_ofNat, ↓reduceDIte, one_ne_zero, ↓reduceIte, Nat.reduceAdd, h2]
    simp [relaxation, crownReluRelaxation, weights, Matrix.vecMul, dotProduct]
    norm_num
  rw [crownUpperCoeff.eq_1]
  simp only [Nat.ofNat_pos, ↓reduceDIte, ↓reduceIte, h1]
  simp [weights, dotProduct]
  exact funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl

/-- The two bounds enclose the network `x ↦ max x 0` on the input interval `[-1, 1]`. -/
example (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    α * x ≤ max x 0 ∧ max x 0 ≤ 1 / 2 * x + 1 / 2 := by
  have h₁ := (relaxation α hα 1 0).lower_le x hx
  have h₂ := (relaxation α hα 1 0).le_upper x hx
  simp only [relaxation, crownReluRelaxation] at h₁ h₂
  refine ⟨by linarith, le_of_le_of_eq h₂ ?_⟩
  norm_num

end CSLibExtTest.MachineLearning.Robustness.CrownBoundPropagation
