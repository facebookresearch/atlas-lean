/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CountingGeneratorsOfUnramifiedProductAlgebras

import Mathlib.Data.Fintype.Prod

open Finset

-- Two copies of the quadratic residue field with i² = -1. The four columns are the
-- constant one and the first three powers of the putative generator. Subtracting the
-- first real-coordinate row from the second gives the following three-by-three minor.
example :
    let mul (a b : ℤ × ℤ) := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
    let det (a b c : ℤ × ℤ × ℤ) :=
      a.1 * (b.2.1 * c.2.2 - b.2.2 * c.2.1) - b.1 * (a.2.1 * c.2.2 - a.2.2 * c.2.1) +
        c.1 * (a.2.1 * b.2.2 - a.2.2 * b.2.1)
    let coords (a b : ℤ × ℤ) := (a.2, b.1 - a.1, b.2)
    let base := (range 3) ×ˢ (range 3)
    let candidates := (base ×ˢ base).filter fun xy ↦
      let a : ℤ × ℤ := (xy.1.1, xy.1.2)
      let b : ℤ × ℤ := (xy.2.1, xy.2.2)
      let a₂ := mul a a
      let b₂ := mul b b
      det (coords a b) (coords a₂ b₂) (coords (mul a₂ a) (mul b₂ b)) % 3 ≠ 0
    candidates.card = 24 ∧ 3 ^ 4 * candidates.card = 1944 := by decide +kernel
