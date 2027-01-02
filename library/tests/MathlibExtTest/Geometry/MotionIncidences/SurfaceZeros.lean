/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MotionIncidences.SurfaceZeros

/-! # The hyperplane at infinity contains no affine crossing -/

namespace MathlibExt.Geometry.MotionIncidences

example (S : Finset Line) : zeros S (MvPolynomial.X 3) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨he, hz⟩ := mem_traceOn.mp hp
  have h := (Cross.spec (p := p) (mem_pairs.mp he).2.2.2.1).2
  change MvPolynomial.eval (location p) (MvPolynomial.X 3) = 0 at hz
  rw [MvPolynomial.eval_X, h] at hz
  exact one_ne_zero hz

end MathlibExt.Geometry.MotionIncidences
