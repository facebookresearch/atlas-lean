/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NoncommRing

/-!
# Trace of the error in lifting a commuting pair

For the commutator of two lifted matrices, we need only that
the product of two copies separated by any matrix vanishes. Cyclic invariance
of trace then makes all terms of a commutator expansion equal.
-/

public section

namespace MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes.MatrixTriple

open Matrix

variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I] (X Y : Matrix I I R)

/-- If the commutator has zero product with itself across every matrix,
the same vanishing holds for the commutators with powers on both sides. -/
private lemma sandwich_powers
    (small : ∀ W, (X * Y - Y * X) * W * (X * Y - Y * X) = 0) (a b : ℕ) (W : Matrix I I R) :
    (Y * X ^ a - X ^ a * Y) * W * (X * Y ^ b - Y ^ b * X) = 0 := by
  have aux (n : ℕ) (V : Matrix I I R) :
      (X * Y - Y * X) * V * (X * Y ^ n - Y ^ n * X) = 0 := by
    induction n generalizing V with
    | zero => simp
    | succ n ih =>
      have r : X * Y ^ (n + 1) - Y ^ (n + 1) * X =
          (X * Y ^ n - Y ^ n * X) * Y + Y ^ n * (X * Y - Y * X) := by
        rw [pow_succ]
        noncomm_ring
      rw [r, mul_add, ← mul_assoc, ih, ← mul_assoc, mul_assoc (X * Y - Y * X) V,
        small, zero_mul, zero_add]
  induction a generalizing W with
  | zero => simp
  | succ a ih =>
    have r : Y * X ^ (a + 1) - X ^ (a + 1) * Y =
        (Y * X ^ a - X ^ a * Y) * X - X ^ a * (X * Y - Y * X) := by
      rw [pow_succ]
      noncomm_ring
    rw [r, sub_mul, sub_mul, mul_assoc (Y * X ^ a - X ^ a * Y) X, ih, mul_assoc (X ^ a),
      mul_assoc (X ^ a), aux, mul_zero, sub_zero]

/-- If the commutator of two square matrices over a commutative ring has zero
product with itself across every matrix, its trace pairing with the ordered
monomial of exponents `a,b` is killed by `b + 1`. This uses
`Matrix.trace_mul_comm` and holds in arbitrary characteristic. -/
theorem trace_error_nsmul
    (small : ∀ W, (X * Y - Y * X) * W * (X * Y - Y * X) = 0) (a b : ℕ) :
    (b + 1) • trace (X ^ a * Y ^ b * (X * Y - Y * X)) = 0 := by
  have formula (n m : ℕ) : trace (X ^ a * Y ^ m * (X * Y ^ (n + 1) - Y ^ (n + 1) * X)) =
      (n + 1) • trace (X ^ a * Y ^ (m + n) * (X * Y - Y * X)) := by
    induction n generalizing m with
    | zero => simp
    | succ n ih =>
      have r : X * Y ^ (n + 1 + 1) - Y ^ (n + 1 + 1) * X =
          (X * Y ^ (n + 1) - Y ^ (n + 1) * X) * Y + Y ^ (n + 1) * (X * Y - Y * X) := by
        rw [pow_succ Y (n + 1)]
        noncomm_ring
      have h := sandwich_powers X Y small a (n + 1) (Y ^ m)
      rw [sub_mul, sub_mul, sub_eq_zero, mul_assoc (X ^ a) Y, ← pow_succ' Y m] at h
      rw [r, mul_add, trace_add, ← mul_assoc, trace_mul_comm _ Y, ← mul_assoc,
        ← mul_assoc Y (X ^ a), h, ih, ← mul_assoc, mul_assoc (X ^ a) (Y ^ m), ← pow_add,
        show m + 1 + n = m + (n + 1) by omega, add_smul (n + 1) 1, one_smul]
  have h := formula b 0
  rw [pow_zero, mul_one, zero_add] at h
  rw [← h, mul_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_comm (X ^ a * Y ^ (b + 1)) X,
    ← mul_assoc, (Commute.self_pow X a).eq, sub_self]

end MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes.MatrixTriple
