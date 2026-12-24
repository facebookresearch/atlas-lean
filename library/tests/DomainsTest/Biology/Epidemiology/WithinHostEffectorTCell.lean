/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.WithinHostEffectorTCell
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for the within-host effector T-cell model

Repeated eigenvalues, absence of a positive equilibrium at the threshold, and a positive
stable focus with saturating activation.
-/

open Domains.Biology.Epidemiology.WithinHostEffectorTCell
open MathlibExt.Analysis.ODE MathlibExt.Biology.Dynamics.PlanarStability

variable (G : ℝ → ℝ) (hb : ∃ B : ℝ, ∀ v ≥ 0, |G v| ≤ B) (hG : G 0 = 0)
  (hd : DifferentiableAt ℝ G 0) (hG' : ∀ v > 0, 0 < deriv G v)

include hb hG hd hG' in
example : IsLocallyExponentiallyStable (fun z : ℝ × ℝ =>
    (z.1 * (1 * (1 - z.1 / 4) - 1 * z.2 - 1), 1 + z.2 * (1 * G z.1 - 1))) (0, 1 / 1) := by
  obtain ⟨-, -, -, -, hn, -⟩ := threshold_and_stability_of_infected 1 4 1 1 1 1 1 G
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hb hG hd hG'
  exact (hn (by norm_num)).2

include hb hG hd hG' in
example : ¬ ∃ z : ℝ × ℝ, 0 < z.1 ∧ 0 < z.2 ∧
    (z.1 * (2 * (1 - z.1 / 4) - 1 * z.2 - 1), 1 + z.2 * (1 * G z.1 - 1)) = 0 := by
  obtain ⟨-, -, -, -, -, -, -, h, -⟩ := threshold_and_stability_of_infected 2 4 1 1 1 1 1 G
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hb hG hd hG'
  intro he
  have := (h.mp he).2
  norm_num at this

example :
    let F := fun z : ℝ × ℝ => (z.1 * (4 * (1 - z.1 / 4) - 1 * z.2 - 1),
      1 + z.2 * (1 * (z.1 / (z.1 + 1)) - 1))
    IsLocallyExponentiallyStable F (1, 2) ∧ linearType (-(3 / 2)) 1 = .stableFocus := by
  let g := fun v : ℝ => v / (v + 1)
  have hder (v : ℝ) (hv : 0 ≤ v) : HasDerivAt g (1 / (v + 1) ^ 2) v := by
    simpa [g] using (hasDerivAt_id' v).fun_div ((hasDerivAt_id' v).add_const 1)
      (by dsimp; positivity)
  have hbound : ∃ B : ℝ, ∀ v ≥ 0, |g v| ≤ B := by
    refine ⟨1, fun v hv => ?_⟩
    dsimp [g]
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
    exact le_add_of_nonneg_right zero_le_one
  have hpos (v : ℝ) (hv : 0 < v) : 0 < deriv g v := by
    rw [(hder v hv.le).deriv]
    positivity
  obtain ⟨-, -, -, -, -, -, -, -, h⟩ := threshold_and_stability_of_infected 4 4 1 1 1 1 1 g
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hbound (by norm_num [g]) (hder 0 le_rfl).differentiableAt hpos
  obtain ⟨-, -, -, -, -, htr, -, hdet, -, -, hstab, htype⟩ := h (1, 2) (by norm_num [g])
  refine ⟨hstab, ?_⟩
  rw [htr, hdet] at htype
  norm_num [(hder 1 zero_le_one).deriv] at htype
  exact htype

#print axioms Domains.Biology.Epidemiology.WithinHostEffectorTCell.threshold_and_stability_of_infected
