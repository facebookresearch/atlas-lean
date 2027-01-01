/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Elasticity.BeamModes
public import PhyslibExt.Elasticity.HingedBeamProblem

/-!
# Hinged unit beam checks

Concrete consumers of `PhyslibExt.Elasticity.HingedBeamProblem`: the sine mode `k = 1` at `a = 1`
and the mode `k = 3` at `a = 2` as solutions, their agreement with the simply supported mode of
`PhyslibExt.Elasticity.BeamModes` at `L = 1`, and candidate displacements that fail one or more
conditions of the problem.

## i. Overview

These are elaboration and non-vacuity checks, not new results: a solution is accepted, and the
wrong initial shape or a wrong end condition is rejected. Three further examples each break exactly
one clause of the problem, the curvature condition at the ends, the rest velocity or the beam
equation, while meeting the rest, and are rejected by the derivatives that the problem supplies.

## ii. Key results

- `PhyslibExtTest.Elasticity.HingedBeamProblem.sinMode_eq_beamMode`: the sine mode of the hinged
  unit beam is the simply supported beam mode of `BeamModes` with `EI = a ^ 4`, `ρA = 1`, `L = 1`.

## iii. Table of contents

- A. Accepted solutions
- B. Rejected data
- C. Each clause of the problem is enforced

## iv. References

- `PhyslibExt.Elasticity.HingedBeamProblem`
- `PhyslibExt.Elasticity.BeamModes`
-/

@[expose] public section

namespace PhyslibExtTest.Elasticity.HingedBeamProblem

open HingedBeam

/-! ## A. Accepted solutions -/

/-- The first sine mode at `a = 1` solves the problem with initial shape `sin (π x)`. -/
example : IsHingedBeamSolution 1 (fun x => Real.sin (1 * Real.pi * x))
    (fun x t => Real.sin (1 * Real.pi * x) * Real.cos (1 ^ 2 * Real.pi ^ 2 * 1 ^ 2 * t)) := by
  simpa using isHingedBeamSolution_sinMode 1 1

/-- The mode `k = 3` at `a = 2`. -/
example : IsHingedBeamSolution 2 (fun x => Real.sin (3 * Real.pi * x))
    (fun x t => Real.sin (3 * Real.pi * x) * Real.cos (3 ^ 2 * Real.pi ^ 2 * 2 ^ 2 * t)) := by
  simpa using isHingedBeamSolution_sinMode 2 3

/-- The sine mode of the hinged unit beam is the simply supported beam mode of `BeamModes` for
`EI = a ^ 4`, `ρA = 1` and `L = 1`, at its modal frequency. -/
lemma sinMode_eq_beamMode (a x t : ℝ) (k : ℕ+) :
    Real.sin (((k : ℕ) : ℝ) * Real.pi * x) *
        Real.cos (((k : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 * a ^ 2 * t) =
      BeamModes.beamMode k 1 (BeamModes.beamFreq (a ^ 4) 1 1 k) x t := by
  have hs : Real.sqrt (a ^ 4 / 1) = a ^ 2 := by
    rw [div_one, show a ^ 4 = (a ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (sq_nonneg a)
  unfold BeamModes.beamMode BeamModes.beamFreq
  rw [hs, div_one]
  congr 2
  ring

/-! ## B. Rejected data -/

/-- The zero displacement does not have the initial shape `sin (π x)`: the initial condition
`y(x, 0) = f(x)` is part of the problem. -/
example (a : ℝ) :
    ¬ IsHingedBeamSolution a (fun x => Real.sin (Real.pi * x)) (fun _ _ => 0) := by
  rintro ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, -, h⟩
  have h2 := (h (1 / 2) ⟨by norm_num, by norm_num⟩).1
  simp only at h2
  have h3 : Real.pi * (1 / 2) = Real.pi / 2 := by ring
  rw [h3, Real.sin_pi_div_two] at h2
  norm_num at h2

/-- A displacement that does not vanish at the end `x = 1` does not satisfy the hinged
condition, whatever the initial shape. -/
example (a : ℝ) (f : ℝ → ℝ) : ¬ IsHingedBeamSolution a f (fun x _ => x) := by
  rintro ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, h, -⟩
  have h2 := (h 1 one_pos).2.2.1
  simp at h2

/-! ## C. Each clause of the problem is enforced -/

/-- The derivative of `u ↦ sin (c * u)`, used by the examples below. -/
private lemma hasDerivAt_sin_mul (c s : ℝ) :
    HasDerivAt (fun u : ℝ => Real.sin (c * u)) (c * Real.cos (c * s)) s := by
  have h : HasDerivAt (fun u : ℝ => c * u) c s := by
    simpa using (hasDerivAt_id s).const_mul c
  exact h.sin.congr_deriv (mul_comm _ _)

/-- The derivative of `u ↦ cos (c * u)`, used by the examples below. -/
private lemma hasDerivAt_cos_mul (c s : ℝ) :
    HasDerivAt (fun u : ℝ => Real.cos (c * u)) (-(c * Real.sin (c * s))) s := by
  have h : HasDerivAt (fun u : ℝ => c * u) c s := by
    simpa using (hasDerivAt_id s).const_mul c
  exact h.cos.congr_deriv (by ring)

/-- **The curvature condition.** The static displacement `x (1 - x)`, which is also the initial
shape, satisfies the beam equation (all its fourth derivatives and its time derivatives vanish) and
vanishes at both ends, and is at rest. Its second derivative is `-2` at the ends, so it is not a
solution, whatever `a` is. -/
example (a : ℝ) :
    ¬ IsHingedBeamSolution a (fun x => x * (1 - x)) (fun x _ => x * (1 - x)) := by
  intro h
  have hg : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x * (1 - x)) (1 - 2 * x) x := fun x =>
    ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_sub 1)).congr_deriv (by ring)
  have hg₁ : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 1 - 2 * x) (-2) x := fun x =>
    (((hasDerivAt_id' x).const_mul 2).const_sub 1).congr_deriv (by ring)
  have := (h.curvature_eq one_pos (g := fun x => x * (1 - x)) (g₁ := fun x => 1 - 2 * x)
    (g₂ := fun _ => -2) (fun _ _ => rfl) hg hg₁).1
  norm_num at this

/-- **The rest velocity.** For `a = 1` and the initial shape `0`, the displacement
`sin (π x) sin (π² t)` satisfies the beam equation, vanishes with its second derivative at the
ends and starts from the shape `0`, but its right derivative at `t = 0` is `π² sin (π x)`, which
is not `0` at `x = 1 / 2`. So it is not a solution. -/
example : ¬ IsHingedBeamSolution 1 (fun _ => 0)
    (fun x t => Real.sin (Real.pi * x) * Real.sin (Real.pi ^ 2 * t)) := by
  rintro ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, -, h⟩
  have hx : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hs : HasDerivAt (fun s : ℝ => Real.sin (Real.pi ^ 2 * s))
      (Real.pi ^ 2 * Real.cos (Real.pi ^ 2 * 0)) 0 := hasDerivAt_sin_mul _ _
  have hd := (hs.const_mul (Real.sin (Real.pi * (1 / 2)))).hasDerivWithinAt (s := Set.Ici 0)
  have h2 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ (h _ hx).2 hd
  have h3 : Real.pi * (1 / 2) = Real.pi / 2 := by ring
  rw [h3, Real.sin_pi_div_two] at h2
  simp at h2
  exact (pow_pos Real.pi_pos 2).ne h2

/-- **The beam equation.** For `a = 1` and the initial shape `sin (π x)`, the static displacement
`sin (π x)` vanishes with its second derivative at the ends and starts at rest in that shape, but
`a⁴ y_xxxx + y_tt` is `π⁴ sin (π x)` there, which is not `0` at `x = 1 / 2`. So it is not a
solution. -/
example : ¬ IsHingedBeamSolution 1 (fun x => Real.sin (Real.pi * x))
    (fun x _ => Real.sin (Real.pi * x)) := by
  intro h
  have hx : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have key := h.beamEquation_eq one_pos
    (g := fun x => Real.sin (Real.pi * x)) (g₁ := fun x => Real.pi * Real.cos (Real.pi * x))
    (g₂ := fun x => -(Real.pi ^ 2 * Real.sin (Real.pi * x)))
    (g₃ := fun x => -(Real.pi ^ 3 * Real.cos (Real.pi * x)))
    (g₄ := fun x => Real.pi ^ 4 * Real.sin (Real.pi * x)) (fun _ _ => rfl)
    (fun x => hasDerivAt_sin_mul _ _)
    (fun x => ((hasDerivAt_cos_mul Real.pi x).const_mul Real.pi).congr_deriv (by ring))
    (fun x => (((hasDerivAt_sin_mul Real.pi x).const_mul (Real.pi ^ 2)).neg).congr_deriv
      (by ring))
    (fun x => (((hasDerivAt_cos_mul Real.pi x).const_mul (Real.pi ^ 3)).neg).congr_deriv
      (by ring))
    hx (u := fun _ => Real.sin (Real.pi * (1 / 2))) (u₁ := fun _ => 0) (u₂ := fun _ => 0)
    (fun _ _ => rfl) (fun s => hasDerivAt_const s _) (fun s => hasDerivAt_const s _)
  have h3 : Real.pi * (1 / 2) = Real.pi / 2 := by ring
  rw [h3, Real.sin_pi_div_two] at key
  simp at key

end PhyslibExtTest.Elasticity.HingedBeamProblem
