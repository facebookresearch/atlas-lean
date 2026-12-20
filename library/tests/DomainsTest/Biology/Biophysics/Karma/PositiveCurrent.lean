/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.Karma.PositiveCurrent
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open Domains.Biology.Biophysics.Karma

namespace KarmaPositiveCurrentTest

-- With the current `1/10`, the point `E = 2` lies on the critical manifold exactly when
-- `n ^ M = 3/2 - (2 - 1/10) / (2 · 4 · (1 - 1/2)) = 41/40`.
example (M : ℕ) (n : ℝ) : fastField M (1 / 10) n 2 = 0 ↔ n ^ M = 41 / 40 := by
  rw [positiveCurrent_eq_zero_iff (by norm_num) (by norm_num)]
  norm_num

-- The ends of the strip: the fast field is `I` at `E = 0` and `I - 4` at `E = 4`.
example (M : ℕ) (n : ℝ) : fastField M (1 / 2) n 0 ≠ 0 ∧ fastField M (1 / 2) n 4 ≠ 0 := by
  obtain ⟨h0, h4⟩ := fastField_zero_four M (1 / 2) n
  rw [h0, h4]
  norm_num

-- The radicand of the non-hyperbolic voltages is nonnegative for the current `1/10`, below `4/9`,
-- and negative for the current `1`, between `4/9` and `4`.
example : 0 ≤ (4 + 3 * (1 / 10 : ℝ)) ^ 2 - 64 * (1 / 10) :=
  (nonhyperbolic_discriminant_nonneg_iff _).2 (Or.inl (by norm_num))

example : ¬ 0 ≤ (4 + 3 * (1 : ℝ)) ^ 2 - 64 * 1 := by
  rw [nonhyperbolic_discriminant_nonneg_iff]
  norm_num

-- At zero current the non-hyperbolic voltages are `0` and `2`, the zero-current fold.
example : lowerFoldVoltage 0 = 0 ∧ upperFoldVoltage 0 = 2 := by
  have h : √((4 + 3 * (0 : ℝ)) ^ 2 - 64 * 0) = 4 := by
    rw [show (4 + 3 * (0 : ℝ)) ^ 2 - 64 * 0 = 4 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  unfold lowerFoldVoltage upperFoldVoltage
  rw [h]
  norm_num

-- At `I = 4/9` the two non-hyperbolic voltages coincide at `4/3`: the middle branch closes.
example : lowerFoldVoltage (4 / 9) = 4 / 3 ∧ upperFoldVoltage (4 / 9) = 4 / 3 := by
  have h : √((4 + 3 * (4 / 9 : ℝ)) ^ 2 - 64 * (4 / 9)) = 0 := by
    rw [show (4 + 3 * (4 / 9 : ℝ)) ^ 2 - 64 * (4 / 9) = 0 by norm_num]
    exact Real.sqrt_zero
  unfold lowerFoldVoltage upperFoldVoltage
  rw [h]
  norm_num

-- With the current `1/4`, the point `E = 1` of the critical manifold lies between
-- `E₋(1/4) = (19 - √105)/16` and `E₊(1/4) = (19 + √105)/16`, so it is repelling.
example (M : ℕ) (n : ℝ) (h : fastField M (1 / 4) n 1 = 0) :
    0 < deriv (fastField M (1 / 4) n) 1 := by
  rw [(deriv_fastField_signs (by norm_num) one_pos (by norm_num) h).1]
  have hs : √((4 + 3 * (1 / 4 : ℝ)) ^ 2 - 64 * (1 / 4)) ^ 2 =
      (4 + 3 * (1 / 4 : ℝ)) ^ 2 - 64 * (1 / 4) := Real.sq_sqrt (by norm_num)
  have h0 := Real.sqrt_nonneg ((4 + 3 * (1 / 4 : ℝ)) ^ 2 - 64 * (1 / 4))
  unfold lowerFoldVoltage upperFoldVoltage
  constructor <;> nlinarith

-- With the current `1/2`, between `4/9` and `4`, every point of the critical manifold in the
-- open strip is attracting.
example (M : ℕ) (n E : ℝ) (hE : 0 < E) (h4 : E < 4) (h : fastField M (1 / 2) n E = 0) :
    deriv (fastField M (1 / 2) n) E < 0 :=
  deriv_fastField_neg (by norm_num) (by norm_num) hE h4 h

-- At zero current the rest state `(0, 0)` is an equilibrium on the voltage axis.
example (M : ℕ) (hM : 0 < M) (ε nB : ℝ) (hε : ε ≠ 0) (hnB : 0 < nB) :
    IsAxisEquilibrium M 0 ε nB 0 := by
  rw [isAxisEquilibrium_iff hM hε hnB]
  norm_num [axisCurrent]

-- At zero current the two equilibria on the voltage axis are the rest state `E = 0` and one
-- voltage strictly between `E_c` and `1`.
example (M : ℕ) (hM : 0 < M) (ε nB : ℝ) (hε : ε ≠ 0) (hnB : 0 < nB) :
    ∃ Eu, axisFoldVoltage < Eu ∧ Eu < 1 ∧
      ∀ E, IsAxisEquilibrium M 0 ε nB E ↔ E = 0 ∨ E = Eu := by
  obtain ⟨El, Eu, -, -, hcEu, hEu1, hiff, -, -⟩ :=
    (axisEquilibria hM hε hnB).1 le_rfl axisFold_spec.2.2.2.1
  have h0 : IsAxisEquilibrium M 0 ε nB 0 := by
    rw [isAxisEquilibrium_iff hM hε hnB]
    norm_num [axisCurrent]
  have hc := axisFold_spec.2.1
  rcases (hiff 0).1 h0 with h | h
  · subst h
    exact ⟨Eu, hcEu, hEu1, hiff⟩
  · linarith

-- At the threshold current `I₀` the only equilibrium on the voltage axis is at `E₋(I₀)`.
example (M : ℕ) (hM : 0 < M) (ε nB : ℝ) (hε : ε ≠ 0) (hnB : 0 < nB) (E : ℝ) :
    IsAxisEquilibrium M axisFoldCurrent ε nB E ↔ E = lowerFoldVoltage axisFoldCurrent := by
  rw [lowerFoldVoltage_axisFoldCurrent]
  exact ((axisEquilibria hM hε hnB).2.1 rfl).1 E

-- With the current `1/10`, above `I₀ = (12 √3 - 20) / 9 ≈ 0.0872`, there is no equilibrium on
-- the voltage axis.
example (M : ℕ) (hM : 0 < M) (ε nB : ℝ) (hε : ε ≠ 0) (hnB : 0 < nB) (E : ℝ) :
    ¬ IsAxisEquilibrium M (1 / 10) ε nB E := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have hlt : axisFoldCurrent < 1 / 10 := by
    unfold axisFoldCurrent
    nlinarith
  exact (axisEquilibria hM hε hnB).2.2 hlt E

end KarmaPositiveCurrentTest
