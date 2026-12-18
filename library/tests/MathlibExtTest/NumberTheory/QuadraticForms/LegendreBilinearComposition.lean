/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticForms.LegendreBilinearComposition

open BinaryQuadraticForm

-- The signed congruences need not select the same middle coefficient as the positive signs.
example : ∃ C : ℤ, 0 < C ∧ (5 : ℤ) ^ 2 + 11 = 2 * 3 * C := by
  obtain ⟨C, _, _, hc, he, _⟩ := legendre_bilinear_composition
    (a := 2) (b := 1) (c := 6) (A := 3) (e := 1) (f := 4) (d := 11) (B := 5)
    (s := 1) (t := -1) (by decide) (by decide) (by exact ⟨-1, 1, by decide⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨C, hc, he⟩
