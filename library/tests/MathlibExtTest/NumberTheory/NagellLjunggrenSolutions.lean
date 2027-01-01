/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NagellLjunggrenSolutions

open MetaMathlibExt

-- The three possible pairs of exponents determine the base and the power.
example (x y : ℕ) (hx : 2 ≤ x) (hy : 2 ≤ y) (h : (x ^ 5 - 1) / (x - 1) = y ^ 2) :
    x = 3 ∧ y = 11 := by
  simpa using nagell_ljunggren_solutions x y 5 2 hx hy (by decide) (by decide) h (Or.inl rfl)

example (x y : ℕ) (hx : 2 ≤ x) (hy : 2 ≤ y) (h : (x ^ 4 - 1) / (x - 1) = y ^ 2) :
    x = 7 ∧ y = 20 := by
  simpa using nagell_ljunggren_solutions x y 4 2 hx hy (by decide) (by decide) h
    (Or.inr (Or.inr (Or.inl (by decide))))

example (x y : ℕ) (hx : 2 ≤ x) (hy : 2 ≤ y) (h : (x ^ 3 - 1) / (x - 1) = y ^ 3) :
    x = 18 ∧ y = 7 := by
  simpa using nagell_ljunggren_solutions x y 3 3 hx hy (by decide) (by decide) h
    (Or.inr (Or.inl (by decide)))

-- The residue condition admits exponent seven, but not exponent five.
example (x y : ℕ) (hx : 2 ≤ x) (hy : 2 ≤ y) : (x ^ 7 - 1) / (x - 1) ≠ y ^ 3 := by
  intro h
  simpa using nagell_ljunggren_solutions x y 7 3 hx hy (by decide) (by decide) h
    (Or.inr (Or.inr (Or.inr ⟨rfl, by decide⟩)))
