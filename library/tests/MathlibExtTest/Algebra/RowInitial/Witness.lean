/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Algebra.RowInitial.Witness

open RowInitial MvPolynomial

-- The empty pivot set has no offset conditions, even for nonconstant polynomials.
example {m n : ℕ} (o : MonomialOrder (Fin m × Fin n))
    (f : MvPolynomial (Fin m × Fin n) ℚ) (hf : f ≠ 0) : ∃ B, tagged B f ≠ 0 := by
  let L : Matrix (Fin m) (Fin n) (MvPolynomial (Fin m × Fin n) ℚ) := 0
  have h : RowLinear L := by simp [L, RowLinear]
  have hu : Feasible L o (o.degree f) (active L o (o.degree f)) 0 := by
    intro b _ i _ hi
    exact (hi.ne_zero (by simp [form, L])).elim
  obtain ⟨B, hb, _⟩ := exists_substitution h hf hu
  exact ⟨B, hb⟩
