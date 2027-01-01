/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The trace identity in `SL(2, ℂ)`

For complex $2 \times 2$ matrices $A$ and $B$ of determinant one,
$\operatorname{tr} A \operatorname{tr} B = \operatorname{tr}(AB) + \operatorname{tr}(AB^{-1})$.
The proof computes both sides from the matrix entries, using that the inverse is the adjugate.

## Main results

* `Matrix.SpecialLinearGroup.trace_mul_trace_eq_trace_mul_add_trace_mul_inv`: the trace identity.

## References

* [W. M. Goldman, *Trace coordinates on Fricke spaces of some simple hyperbolic
  surfaces* (not read; unverified)][goldman2009trace]
-/

public section

namespace Matrix.SpecialLinearGroup

/-- **Trace identity in $\mathrm{SL}(2, \mathbb{C})$.** For all complex $2 \times 2$ matrices $A$
and $B$ of determinant one,
$\operatorname{tr} A \operatorname{tr} B = \operatorname{tr}(AB) + \operatorname{tr}(AB^{-1})$.

Source: [W. M. Goldman, *Trace coordinates on Fricke spaces of some simple hyperbolic surfaces*
(Section 2.2, Theorem 2.2.1, Eq. (2.2.5)) (not read; unverified)][goldman2009trace]. -/
theorem trace_mul_trace_eq_trace_mul_add_trace_mul_inv (A B : SpecialLinearGroup (Fin 2) ℂ) :
    (A : Matrix (Fin 2) (Fin 2) ℂ).trace * (B : Matrix (Fin 2) (Fin 2) ℂ).trace =
      ((A * B : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).trace +
        ((A * B⁻¹ : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).trace := by
  simp only [coe_mul, coe_inv, adjugate_fin_two, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  ring

end Matrix.SpecialLinearGroup
