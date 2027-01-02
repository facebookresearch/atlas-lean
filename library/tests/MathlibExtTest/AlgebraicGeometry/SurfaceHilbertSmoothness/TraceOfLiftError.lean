/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.TraceOfLiftError

open Matrix MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes.MatrixTriple

-- The trace pairing vanishes if the integer multiplier is a unit.
example {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I] (X Y : Matrix I I R)
    (h : ∀ W, (X * Y - Y * X) * W * (X * Y - Y * X) = 0) (a b : ℕ)
    (hu : IsUnit ((↑(b + 1 : ℕ)) : R)) :
    trace (X ^ a * Y ^ b * (X * Y - Y * X)) = 0 := by
  have ht := trace_error_nsmul X Y h a b
  rw [nsmul_eq_mul] at ht
  exact hu.mul_left_cancel (ht.trans (mul_zero _).symm)
