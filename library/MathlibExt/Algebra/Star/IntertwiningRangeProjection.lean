/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Star.Basic

/-!
# Intertwiners preserve range projections in star semigroups

In a semigroup with an involutive star reversing multiplication (for example a star ring),
let `c` and `d` be inner inverses of `a` and `b` (`a c a = a`, `b d b = b`)
such that `a c` and `b d` are self-adjoint, so `a c` and `b d` are the projections onto the ranges of `a`
and `b`. If `x` intertwines `a` with `b` and `a⋆` with `b⋆` (`x a = b x`, `x a⋆ = b⋆ x`), then
`x` also intertwines the range projections: `x (a c) = (b d) x`.

## Main results

* `mul_range_projection_eq_of_intertwining`
-/

@[expose] public section

/-- In a semigroup with an involutive star reversing multiplication (for example a star ring),
if `x * a = b * x`, `x * star a = star b * x`, `a * c * a = a`, `b * d * b = b` and
`a * c`, `b * d` are self-adjoint, then `x * (a * c) = b * d * x`. -/
theorem mul_range_projection_eq_of_intertwining {R : Type*} [Semigroup R] [StarMul R]
    (a b x c d : R)
    (h1 : x * a = b * x)
    (h2 : x * star a = star b * x)
    (h3 : a * c * a = a)
    (h4 : star (a * c) = a * c)
    (h5 : b * d * b = b)
    (h6 : star (b * d) = b * d) :
    x * (a * c) = b * d * x := by
  have hsa : star a * (a * c) = star a := by
    have h : star ((a * c) * a) = star a := congr_arg star h3
    rw [star_mul, h4] at h
    exact h
  have h6' : b * d = star d * star b := by
    rw [← star_mul, h6]
  have hB : b * d * x * (a * c) = b * d * x := by
    calc b * d * x * (a * c)
        = star d * star b * x * (a * c) := by rw [h6']
      _ = star d * (star b * x) * (a * c) := by rw [mul_assoc (star d) (star b) x]
      _ = star d * (x * star a) * (a * c) := by rw [← h2]
      _ = star d * (x * (star a * (a * c))) := by
            rw [mul_assoc (star d) (x * star a) (a * c), mul_assoc x (star a) (a * c)]
      _ = star d * (x * star a) := by rw [hsa]
      _ = star d * (star b * x) := by rw [← h2]
      _ = star d * star b * x := by rw [← mul_assoc (star d) (star b) x]
      _ = b * d * x := by rw [← h6']
  calc x * (a * c)
      = x * a * c := by rw [← mul_assoc]
    _ = b * x * c := by rw [h1]
    _ = b * d * b * x * c := by rw [h5]
    _ = b * d * (b * x) * c := by rw [mul_assoc (b * d) b x]
    _ = b * d * (x * a) * c := by rw [← h1]
    _ = b * d * x * (a * c) := by
          rw [← mul_assoc (b * d) x a, mul_assoc (b * d * x) a c]
    _ = b * d * x := hB
