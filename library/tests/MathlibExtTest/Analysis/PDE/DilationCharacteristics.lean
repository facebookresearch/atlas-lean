/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.DilationCharacteristics

namespace DilationCharacteristicsTest

open MetaMathlibExt Real MathlibExt.Analysis.PDE

/-- For example, for the coordinate function $u(x,t)=x$, the chain rule along the characteristic
through $(s,0)$ applies to $\tau\mapsto se^\tau$. -/
example (s τ : ℝ) :
    HasDerivAt (fun τ => (fun p : Fin 2 → ℝ => p 0) ![s * exp τ, τ])
      (partialDeriv (fun p : Fin 2 → ℝ => p 0) 1 ![s * exp τ, τ] +
        s * exp τ * partialDeriv (fun p : Fin 2 → ℝ => p 0) 0 ![s * exp τ, τ]) τ :=
  hasDerivAt_comp_dilation (u := fun p : Fin 2 → ℝ => p 0) (by fun_prop) s τ

/-- For example, the label $xe^{-t}$ is constant along each characteristic, so its value at $(x,t)$
equals its value at $(xe^{-t},0)$. -/
example (x t : ℝ) :
    (fun p : Fin 2 → ℝ => p 0 * exp (-(p 1))) ![x, t] =
      (fun p : Fin 2 → ℝ => p 0 * exp (-(p 1))) ![x * exp (-t), 0] := by
  refine eq_comp_dilation_zero (w := fun p : Fin 2 → ℝ => p 0 * exp (-(p 1))) (fun s τ => ?_) x t
  have h : (fun τ : ℝ => (fun p : Fin 2 → ℝ => p 0 * exp (-(p 1))) ![s * exp τ, τ]) =
      fun _ => s := by
    funext τ
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  rw [h]
  exact hasDerivAt_const τ s

end DilationCharacteristicsTest
