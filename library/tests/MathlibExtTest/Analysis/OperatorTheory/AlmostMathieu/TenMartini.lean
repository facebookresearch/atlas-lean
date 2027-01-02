/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.OperatorTheory.AlmostMathieu.TenMartini

@[expose] public section

namespace MathlibExt.Analysis.OperatorTheory.AlmostMathieu.TenMartiniTest

open MathlibExt.Analysis.TenMartiniWanted.Analysis.TenMartini
open MathlibExt.Analysis.OperatorTheory.AlmostMathieu

/-- The defining formula determines the operator, so the theorem is about every almost Mathieu
operator, not only about one of them. -/
theorem isAlmostMathieuOperator_unique {α coupling θ : ℝ} {H H' : EllTwo →L[ℂ] EllTwo}
    (h : IsAlmostMathieuOperator α coupling θ H) (h' : IsAlmostMathieuOperator α coupling θ H') :
    H = H' := by
  ext u n
  rw [h u n, h' u n]

/-- Every almost Mathieu operator with irrational frequency and nonzero coupling has totally
disconnected spectrum. -/
example (α coupling θ : ℝ) (hα : Irrational α) (hcoupling : coupling ≠ 0)
    (H : EllTwo →L[ℂ] EllTwo) (h : IsAlmostMathieuOperator α coupling θ H) :
    IsTotallyDisconnected (spectrum ℂ H) := by
  obtain ⟨H', h', -, -, -, hd⟩ := ten_martini_problem α coupling θ hα hcoupling
  rwa [isAlmostMathieuOperator_unique h h']

/-- The critical coupling and a negative coupling above one are covered. -/
example : ∃ H : EllTwo →L[ℂ] EllTwo, IsAlmostMathieuOperator √2 1 0 H ∧
    Perfect (spectrum ℂ H) := by
  obtain ⟨H, h, -, -, hp, -⟩ := ten_martini_problem √2 1 0 irrational_sqrt_two one_ne_zero
  exact ⟨H, h, hp⟩

example : ∃ H : EllTwo →L[ℂ] EllTwo, IsAlmostMathieuOperator √2 (-3) 0 H ∧
    IsTotallyDisconnected (spectrum ℂ H) := by
  obtain ⟨H, h, -, -, -, hd⟩ :=
    ten_martini_problem √2 (-3) 0 irrational_sqrt_two (by norm_num)
  exact ⟨H, h, hd⟩

/-- The spectrum of an almost Mathieu operator is real. -/
example (α coupling θ : ℝ) (z : ℂ) (hz : z ∈ spectrum ℂ (schrOp (amoPot coupling α θ))) :
    z.im = 0 :=
  im_eq_zero_of_mem_spectrum hz

end MathlibExt.Analysis.OperatorTheory.AlmostMathieu.TenMartiniTest
