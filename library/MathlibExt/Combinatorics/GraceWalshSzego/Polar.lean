/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import MathlibExt.Combinatorics.GraceWalshSzego.Reciprocals

/-!
# Polar derivatives on a disc

The logarithmic derivative sums over the multiset of roots, counting multiplicities.
Factoring out the value of the polynomial reduces the polar derivative estimate to
the reciprocal sum bound, including the empty sum for a nonzero constant.
-/

namespace MathlibExt.Combinatorics.GraceWalshSzego

/-- If `p` has no zero in the open disc of radius `R` about zero and `w` lies inside,
then the polar derivative `n p(x) + (w - x) p'(x)` has no zero there for every
positive degree bound `n`. Derived here from the logarithmic derivative formula. -/
public lemma polar_ne_zero {p : Polynomial ℂ} {n : ℕ} {R : ℝ} {x w : ℂ}
    (hn : 0 < n) (hdeg : p.natDegree ≤ n) (hx : ‖x‖ < R) (hw : ‖w‖ < R)
    (hfree : ∀ z : ℂ, ‖z‖ < R → p.eval z ≠ 0) :
    (n : ℂ) * p.eval x + (w - x) * p.derivative.eval x ≠ 0 := by
  have hx₀ := hfree x hx
  have hr (z : ℂ) (hz : z ∈ p.roots) : R ≤ ‖z‖ :=
    le_of_not_gt fun h => hfree z h (Polynomial.isRoot_of_mem_roots hz)
  have hs := reciprocal_sum_ne hn hx hw p.roots (p.card_roots'.trans hdeg) hr
  rw [(IsAlgClosed.splits p).eval_derivative_eq_eval_mul_sum hx₀,
    mul_left_comm (w - x) (p.eval x), mul_comm (n : ℂ) (p.eval x), ← mul_add]
  simpa only [one_div] using mul_ne_zero hx₀ hs

end MathlibExt.Combinatorics.GraceWalshSzego
