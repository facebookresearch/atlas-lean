/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.EnergyFunctionConservation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-! # Tests for the conservation of the energy function

On the line, the Lagrangian `L t x v = v ^ 2 / 2 + t * x`, a unit mass pushed by the force `t` at
time `t`, depends on time. The solution `q t = t ^ 3 / 6` of its Euler–Lagrange equation
`q'' = t` has energy `q' ^ 2 / 2 - t q`, which changes at the rate `-∂ₜL = -q t`; this applies the
general rate formula on a configuration space that is not of the form `Fin n → ℝ`. The energy
function of the natural Lagrangian `vᵀ M v / 2 - 3` with the matrix `M = !![0, 1; 0, 0]`, which is
not symmetric, is `vᵀ M v / 2 + 3`. -/

open Set Matrix Domains.Physics.EnergyFunctionConservation

namespace DomainsTest.Physics.EnergyFunctionConservation

-- The velocity of `q t = t ^ 3 / 6`.
private lemma deriv_cube_div_six : deriv (fun r : ℝ => r ^ 3 / 6) = fun s => s ^ 2 / 2 := by
  funext s
  rw [((hasDerivAt_pow 3 s).div_const 6).deriv]
  ring

-- The momentum and the force of `L t x v = v ^ 2 / 2 + t * x`, as linear forms on `ℝ`.
private lemma fderiv_kinetic (c v : ℝ) :
    fderiv ℝ (fun w : ℝ => w ^ 2 / 2 + c) v = v • ContinuousLinearMap.id ℝ ℝ := by
  rw [(((hasDerivAt_pow 2 v).div_const 2).add_const c).hasFDerivAt.fderiv]
  ext
  simp

private lemma fderiv_force (c s x : ℝ) :
    fderiv ℝ (fun y : ℝ => c + s * y) x = s • ContinuousLinearMap.id ℝ ℝ := by
  rw [(((hasDerivAt_id' x).const_mul s).const_add c).hasFDerivAt.fderiv]
  ext
  simp

-- The time-dependent Lagrangian `L t x v = v ^ 2 / 2 + t * x`: along `q t = t ^ 3 / 6` the energy
-- changes at the rate `-q t`.
example (t : ℝ) :
    HasDerivAt (fun s => fderiv ℝ (fun w => w ^ 2 / 2 + s * (s ^ 3 / 6))
        (deriv (fun r : ℝ => r ^ 3 / 6) s) (deriv (fun r : ℝ => r ^ 3 / 6) s) -
        ((deriv (fun r : ℝ => r ^ 3 / 6) s) ^ 2 / 2 + s * (s ^ 3 / 6)))
      (-(t ^ 3 / 6)) t := by
  have hL : ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ => p.2.2 ^ 2 / 2 + p.1 * p.2.1)
      (univ ×ˢ univ ×ˢ univ) :=
    (by fun_prop : ContDiff ℝ 2 fun p : ℝ × ℝ × ℝ => p.2.2 ^ 2 / 2 + p.1 * p.2.1).contDiffOn
  have hq : ContDiffOn ℝ 2 (fun r : ℝ => r ^ 3 / 6) univ :=
    (by fun_prop : ContDiff ℝ 2 fun r : ℝ => r ^ 3 / 6).contDiffOn
  have hEL : deriv (fun s => fderiv ℝ (fun w => w ^ 2 / 2 + s * (s ^ 3 / 6))
        (deriv (fun r : ℝ => r ^ 3 / 6) s)) t =
      fderiv ℝ (fun y => (deriv (fun r : ℝ => r ^ 3 / 6) t) ^ 2 / 2 + t * y) (t ^ 3 / 6) := by
    simp only [deriv_cube_div_six, fderiv_kinetic, fderiv_force]
    rw [(((hasDerivAt_pow 2 t).div_const 2).smul_const (ContinuousLinearMap.id ℝ ℝ)).deriv]
    congr 1
    ring
  have h := hasDerivAt_energyFunction (I := univ) (U := univ) (L := fun s x v => v ^ 2 / 2 + s * x)
    (q := fun r => r ^ 3 / 6) isOpen_univ isOpen_univ hL hq (fun _ _ => trivial) (mem_univ t) hEL
  refine h.congr_deriv ?_
  rw [(((hasDerivAt_id' t).mul_const (t ^ 3 / 6)).const_add
    ((deriv (fun r : ℝ => r ^ 3 / 6) t) ^ 2 / 2)).deriv, one_mul]

-- `M = !![0, 1; 0, 0]` is not symmetric.
example : ¬ (!![(0 : ℝ), 1; 0, 0]).IsSymm := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp at this

-- The energy function of `vᵀ M v / 2 - 3` at `v = (1, 2)` is `vᵀ M v / 2 + 3 = 4`.
example : fderiv ℝ (fun w : Fin 2 → ℝ => 1 / 2 * (w ⬝ᵥ !![(0 : ℝ), 1; 0, 0] *ᵥ w) - 3) ![1, 2]
      ![1, 2] - (1 / 2 * (![1, 2] ⬝ᵥ !![(0 : ℝ), 1; 0, 0] *ᵥ ![1, 2]) - 3) = 4 := by
  have h : fderiv ℝ (fun w : Fin 2 → ℝ => 1 / 2 * (w ⬝ᵥ !![(0 : ℝ), 1; 0, 0] *ᵥ w) - 3) ![1, 2]
      ![1, 2] - (1 / 2 * (![1, 2] ⬝ᵥ !![(0 : ℝ), 1; 0, 0] *ᵥ ![1, 2]) - 3) =
      1 / 2 * (![1, 2] ⬝ᵥ !![(0 : ℝ), 1; 0, 0] *ᵥ ![1, 2]) + 3 :=
    energyFunction_naturalLagrangian (fun _ => !![(0 : ℝ), 1; 0, 0]) (fun _ => 3) 0 ![1, 2]
  rw [h]
  simp [dotProduct, mulVec, Fin.sum_univ_two]
  norm_num

end DomainsTest.Physics.EnergyFunctionConservation
