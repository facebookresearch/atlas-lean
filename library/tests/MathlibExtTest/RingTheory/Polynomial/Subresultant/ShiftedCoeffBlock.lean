/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Polynomial.Subresultant.ShiftedCoeffBlock

open Polynomial

variable {R : Type*} [CommRing R] (f g : R[X])

-- For two cubics at order one the rows are Xf, f, Xg, g and the columns are 4, 3, 2.
example (hf : f.degree = 3) (hg : g.degree = 3) :
    let B := subresultantShiftedCoeffBlock f g (m := 3) (n := 3) 1 hf hg (by decide)
    B 0 0 = f.coeff 3 ∧ B 1 0 = 0 ∧ B 2 1 = g.coeff 2 ∧ B 3 2 = g.coeff 2 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

-- At order zero the last column can be below the shift, even for a nonzero constant term.
example (hf : f.degree = 1) (hg : g.degree = 3) :
    subresultantShiftedCoeffBlock f g (m := 1) (n := 3) 0 hf hg (by decide) 0 2 = 0 := by
  rfl

-- At the smaller degree either block can disappear.
example (hf : f.degree = 3) (hg : g.degree = 1) :
    subresultantShiftedCoeffBlock f g (m := 3) (n := 1) 1 hf hg (by decide) 0 0 =
      g.coeff 1 := by
  rfl

example (hf : f.degree = 1) (hg : g.degree = 3) :
    subresultantShiftedCoeffBlock f g (m := 1) (n := 3) 1 hf hg (by decide) 0 0 =
      f.coeff 1 := by
  rfl

-- A constant and a linear polynomial give one row and no columns.
example (hf : f.degree = 0) (hg : g.degree = 1) : Matrix (Fin 1) (Fin 0) R :=
  subresultantShiftedCoeffBlock f g (m := 0) (n := 1) 0 hf hg (by decide)
