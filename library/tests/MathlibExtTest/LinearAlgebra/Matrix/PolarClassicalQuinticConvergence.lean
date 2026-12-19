/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.Matrix.PolarClassicalQuinticConvergence
import MathlibExt.LinearAlgebra.Matrix.PolarPolynomialIterationTendstoPolarNewtonSchulzIterateOfCompactSvd
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for classical quintic convergence
-/

open Filter Matrix Set
open scoped Topology

-- The right singular vector is `(0, -1)` and the singular value is `1/2`.
example :
    let X : Matrix (Fin 1) (Fin 2) ℝ := of fun _ j => if j = 1 then -(1 / 2) else 0
    Tendsto (fun k : ℕ => (oddPolarPolynomialEval polarClassicalQuintic)^[k] X) atTop
      (𝓝 (!![0, -1] : Matrix (Fin 1) (Fin 2) ℝ)) := by
  let X : Matrix (Fin 1) (Fin 2) ℝ := of fun _ j => if j = 1 then -(1 / 2) else 0
  let V : Matrix (Fin 2) (Fin 1) ℝ := of fun i _ => if i = 1 then -1 else 0
  have hU : (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * 1 = 1 := by simp
  have hV : Vᵀ * V = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [V, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
  have hX : X = 1 * diagonal (fun _ : Fin 1 => (1 / 2 : ℝ)) * Vᵀ := by
    rw [Matrix.one_mul]
    ext i j
    by_cases hj : j = 1 <;> simp [X, V, Matrix.diagonal_mul, hj]
  have hpolar : X.polarFactor = !![0, -1] := by
    rw [hX, polarFactor_compact_svd 1 V _ hU hV (fun _ => by norm_num), Matrix.one_mul]
    ext i j
    fin_cases i
    fin_cases j <;> norm_num [V]
  change Tendsto (fun k : ℕ => (oddPolarPolynomialEval polarClassicalQuintic)^[k] X) atTop _
  rw [← hpolar]
  exact tendsto_polarClassicalQuintic_iterate X 1 V (fun _ => 1 / 2) hU hV hX
    (fun _ => by norm_num [mem_Ioc])

-- A rank-zero compact SVD of a zero matrix with nonempty row and column types.
example : Tendsto
    (fun k : ℕ => (oddPolarPolynomialEval polarClassicalQuintic)^[k]
      (0 : Matrix (Fin 2) (Fin 1) ℝ)) atTop (𝓝 0) := by
  simpa only [polarFactor_zero] using
    (tendsto_polarClassicalQuintic_iterate (0 : Matrix (Fin 2) (Fin 1) ℝ)
      (0 : Matrix (Fin 2) (Fin 0) ℝ) (0 : Matrix (Fin 1) (Fin 0) ℝ)
      (fun i => Fin.elim0 i) (Matrix.ext fun i _ => Fin.elim0 i)
      (Matrix.ext fun i _ => Fin.elim0 i) (by simp) (fun i => Fin.elim0 i))
