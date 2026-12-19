/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import MathlibExt.Analysis.Numerical.InterpolatoryQuadrature

open MetaMathlibExt Finset

namespace MathlibExtTest.Analysis.Numerical.InterpolatoryQuadrature

noncomputable section

/-- With one node (`n = 0`) the only Lagrange basis polynomial is `1`, so the rule is exact on
constants exactly when its coefficient is the mass of the weight. -/
example {a b : ℝ} (W : QuadratureWeight a b) (Q : QuadratureRule a b 1) :
    Q.ExactUpTo W 0 ↔ Q.coeff 0 = W.weightedIntegral fun _ ↦ 1 := by
  have h := (QuadratureRule.interpolatory_quadrature.1 0 W Q
    (fun i j _ ↦ Fin.ext (by have := i.isLt; have := j.isLt; omega))).1
  have hu : (univ : Finset (Fin 1)) = {0} := rfl
  rw [h, hu]
  simp [Lagrange.basis_singleton]

/-- The interpolatory weight of the left node of the trapezoidal rule on `[0, 1]` is `1/2`. -/
example : (QuadratureWeight.one zero_lt_one).weightedIntegral
    (Lagrange.basis univ ![(0 : ℝ), 1] 0).eval = 1 / 2 := by
  have h := (QuadratureRule.interpolatory_quadrature (a := 0) (b := 1)).2 zero_lt_one
    (fun x ↦ 1 - x)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h
  linarith [h.1]

/-- The interpolatory weight of the midpoint of Simpson's rule on `[0, 1]` is `2/3`. -/
example : (QuadratureWeight.one zero_lt_one).weightedIntegral
    (Lagrange.basis univ ![(0 : ℝ), 1 / 2, 1] 1).eval = 2 / 3 := by
  have h := (QuadratureRule.interpolatory_quadrature (a := 0) (b := 1)).2 zero_lt_one
    (fun x ↦ x * (1 - x))
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] at h
  norm_num at h
  linarith

end

end MathlibExtTest.Analysis.Numerical.InterpolatoryQuadrature
