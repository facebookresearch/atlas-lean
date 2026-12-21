/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.MeanShearStressRadiusAdaptation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the mean-shear-stress radius adaptation model

The parameters `r_min = 1/2`, `Q = 4`, `C = 1`, target `1` and the conductance `κ(r) = r⁴`
satisfy every hypothesis of `meanShearStressRadiusAdaptation`. With them the shear stress at
radii `(1, 2)` is `(2/17, 4/17)`; the constant radii `(1, 1)` are a symmetric equilibrium and an
admissible solution on every time set; the constant radii `(2, 2)` are not a symmetric
equilibrium, and they are not a solution on all times, since there the field is nonzero; the
constant radii `(1/4, 1/4)` lie below the minimum radius and are not a solution on any nonempty
time set.
-/

namespace DomainsTest.Biology.Physiology.MeanShearStressRadiusAdaptation

open WantedExt.Biology.MeanShearStressRadiusAdaptationWanted

/-- The conductance–radius function of the examples: `κ(r) = r⁴`, positive on positive radii. -/
private noncomputable def κ₄ (r : ℝ) : ℝ := r ^ 4

private lemma κ₄_pos : ∀ r : ℝ, 0 < r → 0 < κ₄ r := fun _ hr => pow_pos hr 4

/-- The model with `r_min = 1/2`, `Q = 4`, `C = 1`, target `1` and `κ(r) = r⁴`. -/
private noncomputable def M : Model (1 / 2) 4 1 1 κ₄ :=
  meanShearStressRadiusAdaptation (1 / 2) 4 1 1 κ₄ (by norm_num) κ₄_pos (by norm_num)
    one_ne_zero

/-- The shear stress at radii `(1, 2)`: `4 · 1 / (2 (1 + 16)) = 2/17` and `4 · 2 / 34 = 4/17`. -/
example : M.shearStress ![1, 2] 0 = 2 / 17 ∧ M.shearStress ![1, 2] 1 = 4 / 17 := by
  constructor <;> norm_num [M.shearStress_eq, κ₄]

/-- The field at radii `(1, 2)`: `(2/17 - 1) (1 - 1/2) = -15/34` and
`(4/17 - 1) (2 - 1/2) = -39/34`. -/
example : M.field ![1, 2] 0 = -15 / 34 ∧ M.field ![1, 2] 1 = -39 / 34 := by
  constructor <;> norm_num [M.field_eq, M.shearStress_eq, κ₄]

/-- The common radius `1` is a symmetric equilibrium: `4 · 1 / (2 (1 + 1)) = 1`. -/
example : M.IsSymmetricEquilibrium 1 := by
  rw [M.isSymmetricEquilibrium_iff]
  refine ⟨by norm_num, fun i => ?_⟩
  norm_num [M.shearStress_eq, κ₄]

/-- The common radius `2` is not: its shear stress is `4 · 2 / (2 (16 + 16)) = 1/8`. -/
example : ¬ M.IsSymmetricEquilibrium 2 := by
  rw [M.isSymmetricEquilibrium_iff]
  rintro ⟨-, h⟩
  have := h 0
  norm_num [M.shearStress_eq, κ₄] at this

/-- The field vanishes at the equilibrium radii `(1, 1)`. -/
private lemma field_one : M.field (fun _ => 1) = 0 := by
  funext i
  norm_num [M.field_eq, M.shearStress_eq, κ₄]

/-- The constant radii `(1, 1)` are an admissible solution on every set of times. -/
example (s : Set ℝ) : M.IsSolution (fun _ _ => 1) s := by
  rw [M.isSolution_iff]
  refine ⟨fun _ _ _ => by norm_num, fun t _ => ?_⟩
  change HasDerivWithinAt _ (M.field fun _ => 1) s t
  rw [field_one]
  exact hasDerivWithinAt_const t s _

/-- The constant radii `(2, 2)` are not a solution on all times: a constant curve has derivative
`0`, but the field there is `(1/8 - 1) (2 - 1/2) = -21/16` in each coordinate. -/
example : ¬ M.IsSolution (fun _ _ => 2) Set.univ := by
  rw [M.isSolution_iff]
  rintro ⟨-, h⟩
  have hd := (h 0 (Set.mem_univ 0)).hasDerivAt Filter.univ_mem
  have h0 := hd.unique (hasDerivAt_const (0 : ℝ) (fun _ : Fin 2 => (2 : ℝ)))
  have := congrFun h0 0
  norm_num [M.field_eq, M.shearStress_eq, κ₄] at this

/-- The constant radii `(1/4, 1/4)` lie below the minimum radius `1/2`, so they are not a
solution on any nonempty set of times. -/
example (s : Set ℝ) (hs : s.Nonempty) : ¬ M.IsSolution (fun _ _ => 1 / 4) s := by
  rw [M.isSolution_iff]
  rintro ⟨h, -⟩
  obtain ⟨t, ht⟩ := hs
  have := h t ht 0
  norm_num at this

end DomainsTest.Biology.Physiology.MeanShearStressRadiusAdaptation
