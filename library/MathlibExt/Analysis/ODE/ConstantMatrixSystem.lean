/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Homogeneous first-order systems with constant matrix coefficients

The matrix `A` is fixed, and time is real even when the vector components are complex.
The solution predicate on a time set is equivalent to the componentwise equations on that set.

## References

- [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
  (ed. 6, version 6.12, §§3.3–3.4, pp. 136–137, 140)][lebl2026diffyqs612].
-/

@[expose] public section

namespace MathlibExt.Analysis.ODE.ConstantMatrixSystem

open scoped BigOperators

variable {K : Type*} [NormedRing K] [NormedSpace ℝ K] {n : ℕ}

/-- A real-time curve `x` of columns solves the homogeneous first-order system with constant
matrix `A` on `s` when it is an integral curve of the time-independent vector field `y ↦ A y`
(Mathlib's `IsIntegralCurveOn`). Its derivative within `s` at each `t ∈ s` is `A *ᵥ x t`.
For an interval this uses the derivative relative to the interval at any included endpoint;
there is no condition at times outside `s`. The coefficient type `K` is a normed ring and a
real normed space, for example `ℝ` or `ℂ`.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(ed. 6, version 6.12, §§3.3–3.4, pp. 136–137, 140)][lebl2026diffyqs612]. -/
def IsSolutionOn (A : Matrix (Fin n) (Fin n) K) (s : Set ℝ) (x : ℝ → Fin n → K) : Prop :=
  IsIntegralCurveOn x (fun _ y => A.mulVec y) s

/-- The constant-matrix equation holds on `s` if and only if each coordinate `i` has
within-set derivative `∑ j, A i j * x t j` at each `t ∈ s`.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(ed. 6, version 6.12, §3.3, pp. 136–137)][lebl2026diffyqs612]. -/
theorem isSolutionOn_iff_components (A : Matrix (Fin n) (Fin n) K)
    (s : Set ℝ) (x : ℝ → Fin n → K) :
    IsSolutionOn A s x ↔ ∀ t ∈ s, ∀ i,
      HasDerivWithinAt (fun τ => x τ i) (∑ j, A i j * x t j) s t := by
  simp only [IsSolutionOn, IsIntegralCurveOn, hasDerivWithinAt_pi, Matrix.mulVec_apply_eq_sum]

end MathlibExt.Analysis.ODE.ConstantMatrixSystem
