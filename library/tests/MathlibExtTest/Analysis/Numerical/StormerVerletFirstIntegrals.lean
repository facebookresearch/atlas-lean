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
