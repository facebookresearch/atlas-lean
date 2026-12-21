/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.StormerVerletFirstIntegrals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Matrix

namespace MathlibExt.Analysis.Numerical

-- Angular momentum `q₁ v₂ - q₂ v₁` of a planar central force `f q = -q` is preserved: it is
-- `v ⬝ᵥ (C *ᵥ q)` with the skew-symmetric `C = !![0, -1; 1, 0]` and `c = 0`.
example (h : ℝ) (q v : Fin 2 → ℝ) :
    let z := stormerVerlet (fun x : Fin 2 → ℝ ↦ -x) h (q, v)
    z.2 ⬝ᵥ (!![0, -1; 1, 0] *ᵥ z.1 + 0) = v ⬝ᵥ (!![0, -1; 1, 0] *ᵥ q + 0) := by
  refine ((stormerVerlet_firstIntegrals h).1 2 (fun x ↦ -x)).2 !![0, -1; 1, 0] 0 ?_ q v
  intro q v
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

-- Part 1: for the constant field `f q = (1, 0)`, `I (q, v) = v 1` (`b = 0`, `c = (0, 1)`) is a
-- linear first integral, so one step leaves the second velocity component unchanged.
example (h : ℝ) (q v : Fin 2 → ℝ) :
    (stormerVerlet (fun _ : Fin 2 → ℝ ↦ ![1, 0]) h (q, v)).2 1 = v 1 := by
  have := (((stormerVerlet_firstIntegrals h).1 2 (fun _ ↦ ![1, 0])).1 0 ![0, 1]
    (fun _ _ ↦ by simp [dotProduct, Fin.sum_univ_two])).2.2.2 q v
  simpa [dotProduct, Fin.sum_univ_two] using this

-- Part 1 forces `b = 0`: the zero field has no linear first integral `b ⬝ᵥ q + c ⬝ᵥ v` with `b ≠ 0`.
example (b c : Fin 1 → ℝ) (hI : ∀ q v : Fin 1 → ℝ, b ⬝ᵥ v + c ⬝ᵥ (fun _ ↦ 0) q = 0) : b = 0 :=
  (((stormerVerlet_firstIntegrals 1).1 1 (fun _ ↦ 0)).1 b c hI).1

-- The energy of the oscillator with `ω = h = 1` moves from `1 / 2` to `5 / 8` in one step.
example : let z := stormerVerlet (fun x : ℝ ↦ -(1 ^ 2 * x)) 1 (0, 1)
    z.2 ^ 2 / 2 + 1 ^ 2 * z.1 ^ 2 / 2 = 5 / 8 := by
  norm_num [stormerVerlet, verletHalfVelocity]

-- At `h ω = 2` the eigenvalues still have modulus one; at `h ω = 3` one of them does not.
example : ∀ μ : ℂ, (∃ w : Fin 2 → ℂ, w ≠ 0 ∧
    (!![1 - ((2 : ℝ) * 1) ^ 2 / 2, -((2 : ℝ) * 1) * (1 - ((2 : ℝ) * 1) ^ 2 / 4);
      (2 : ℝ) * 1, 1 - ((2 : ℝ) * 1) ^ 2 / 2] : Matrix (Fin 2) (Fin 2) ℝ).map
      (fun x : ℝ ↦ (x : ℂ)) *ᵥ w = μ • w) → ‖μ‖ = 1 :=
  (((stormerVerlet_firstIntegrals 2).2 1 one_pos).2.2).2 (by norm_num)

example : ¬ ∀ μ : ℂ, (∃ w : Fin 2 → ℂ, w ≠ 0 ∧
    (!![1 - ((3 : ℝ) * 1) ^ 2 / 2, -((3 : ℝ) * 1) * (1 - ((3 : ℝ) * 1) ^ 2 / 4);
      (3 : ℝ) * 1, 1 - ((3 : ℝ) * 1) ^ 2 / 2] : Matrix (Fin 2) (Fin 2) ℝ).map
      (fun x : ℝ ↦ (x : ℂ)) *ᵥ w = μ • w) → ‖μ‖ = 1 := fun hall ↦ by
  have := (((stormerVerlet_firstIntegrals 3).2 1 one_pos).2.2).1 hall
  norm_num [abs_of_pos] at this

/--
info: 'MathlibExt.Analysis.Numerical.stormerVerlet_firstIntegrals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stormerVerlet_firstIntegrals

end MathlibExt.Analysis.Numerical
