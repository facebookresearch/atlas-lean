/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.TraceCentralizer

open Matrix MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes

universe u

-- The sign for correcting an error is opposite the sign of the commutator.
example {k : Type u} [Field k] {n : ℕ} (t : MatrixTriple k n)
    (ht : t.Cyclic) (hc : Commute t.X t.Y) (C : Matrix (Fin n) (Fin n) k)
    (h : ∀ a b : ℕ, trace (t.X ^ a * t.Y ^ b * C) = 0) :
    ∃ A B, C + ((A * t.Y - t.Y * A) + (t.X * B - B * t.X)) = 0 := by
  obtain ⟨⟨A, B⟩, he⟩ := t.mem_range_variation ht hc (-C) (by
    intro a b
    rw [mul_neg, trace_neg, h, neg_zero])
  exact ⟨A, B, show C + t.variation (A, B) = 0 by rw [he, add_neg_cancel]⟩
