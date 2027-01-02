/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.MadelungHydrodynamicForm
import all MathlibExt.Physics.ProbabilityCurrentContinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A spatially uniform charged wave

Use amplitude two, zero phase, unit mass and charge, and a vector potential whose three
components equal time. The scalar potential must cancel the kinetic energy, and the current
is nonzero for `t ≠ 0` even though the phase is constant.
-/

namespace DomainsTest.Physics.MadelungHydrodynamicForm

open WantedExt.Physics ProbabilityCurrentContinuity

local notation "Spacetime" => ℝ × (Fin 3 → ℝ)

private def potential (p : Spacetime) (_ : Fin 3) : ℝ := p.1

private theorem space_const (c : ℝ) (j : Fin 3) :
    spatialPartial (fun _ : Spacetime => c) j = fun _ => 0 := by
  funext p
  simp [spatialPartial, lineDeriv]

private theorem time_const (c : ℝ) : timePartial (fun _ : Spacetime => c) = fun _ => 0 := by
  funext p
  simp [timePartial]

private theorem space_potential (j : Fin 3) : spatialPartial potential j = fun _ => 0 := by
  funext p
  change deriv (fun _ : ℝ => fun _ : Fin 3 => p.1) 0 = 0
  exact deriv_const _ _

private theorem uniform_wave (φ : ℝ → ℝ) (hφ : Continuous φ) :
    let solves := ∀ p : Spacetime, 0 = kineticOperator 1 1 potential (fun _ => 2) p / 2 +
      (φ p.1 : ℂ) * 2
    (solves ↔ ∀ t, φ t = -(3 * t ^ 2 / 2)) ∧
      (solves → ∀ p j, current 1 1 1 potential (fun _ => 2) p j = -4 * p.1) ∧
      (ContDiff ℝ 1 φ → solves → ∀ p, timePartial (fun r : Spacetime => -r.1) p = -1) := by
  intro solves
  have h := madelung_hydrodynamic_form Set.univ isOpen_univ Set.univ isOpen_univ inferInstance
    1 1 1 zero_lt_one zero_lt_one (fun p => φ p.1) potential (fun _ => 2) (fun _ => 0)
    (hφ.comp continuous_fst).continuousOn (by unfold potential; fun_prop)
    (by intro j p _; rw [space_potential]; exact hasDerivAt_const (0 : ℝ) (potential p))
    (fun j => (space_potential j).symm ▸ continuousOn_const)
    (by intros; norm_num)
    (by intros; rw [time_const]; exact hasDerivAt_const (𝕜 := ℝ) _ _)
    ((time_const 2).symm ▸ continuousOn_const)
    (by intros; rw [space_const]; exact hasDerivAt_const (𝕜 := ℝ) _ _)
    (fun j => (space_const 2 j).symm ▸ continuousOn_const)
    (by intros; rw [space_const, space_const]; exact hasDerivAt_const (𝕜 := ℝ) _ _)
    (by intros; rw [space_const, space_const]; exact continuousOn_const)
    (by intros; rw [time_const]; exact hasDerivAt_const (𝕜 := ℝ) _ _)
    ((time_const 0).symm ▸ continuousOn_const)
    (by intros; rw [space_const]; exact hasDerivAt_const (𝕜 := ℝ) _ _)
    (fun j => (space_const 0 j).symm ▸ continuousOn_const)
    (by intros; rw [space_const, space_const]; exact hasDerivAt_const (𝕜 := ℝ) _ _)
    (by intros; rw [space_const, space_const]; exact continuousOn_const)
  have he := h.1
  have hj := h.2.1
  simp [spatialPartial, lineDeriv, timePartial, potential] at he hj
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hsol t
      linarith only [he.mp (fun t x => hsol (t, x)) t]
    · intro hc p
      apply he.mpr _ p.1 p.2
      intro t
      rw [hc]
      ring
  · intro hsol p j
    have hcur := hj (he.mp (fun t x => hsol (t, x))) p.1 p.2 j
    convert hcur using 1
    ring

  · intro hreg hsol p
    have hj' := he.mp (fun t x => hsol (t, x))
    have hforce := h.2.2 contDiffOn_const contDiffOn_const
      (hreg.comp contDiff_fst).contDiffOn (by unfold potential; fun_prop) (by
        simpa [spatialPartial, lineDeriv, timePartial, potential] using hj') p (by simp) 0
    have ht : timePartial (fun r : Spacetime => r.1) p = 1 := (hasDerivAt_id' p.1).deriv
    simpa [ht, spatialPartial, lineDeriv, potential, cross_apply] using hforce

-- Without a compensating scalar potential the constant wave does not solve the equation.
example : ¬ ∀ p : Spacetime, 0 = kineticOperator 1 1 potential (fun _ => 2) p / 2 := by
  intro h
  have hφ := (uniform_wave (fun _ => 0) continuous_const).1.mp (by simpa using h) 1
  norm_num at hφ

-- With the compensating potential the particle current at time one is −4 in each direction.
example (x : Fin 3 → ℝ) (j : Fin 3) :
    current 1 1 1 potential (fun _ => 2) (1, x) j = -4 := by
  have h := uniform_wave (fun t => -(3 * t ^ 2 / 2)) (by fun_prop)
  simpa using h.2.1 (h.1.mpr (fun _ => rfl)) (1, x) j

-- The time-dependent vector potential gives the acceleration −1 in each component.
example (p : Spacetime) : timePartial (fun r : Spacetime => -r.1) p = -1 := by
  have h := uniform_wave (fun t => -(3 * t ^ 2 / 2)) (by fun_prop)
  exact h.2.2 (by fun_prop) (h.1.mpr (fun _ => rfl)) p

end DomainsTest.Physics.MadelungHydrodynamicForm
