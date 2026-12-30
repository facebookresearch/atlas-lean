/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Defs

/-!
# The up-neighbour properties determine the enumeration of the octant grid: wanted statement

List the points `(x, y)` of `ℕ × ℕ` with `x ≤ y` line by line: first `(0, 0)`, and then, for
`y = 1, 2, 3, …` in turn, the points `(0, y), (1, y), …, (y, y)`. Counting from `0`, the point
`(x, y)` comes at position `y (y + 1) / 2 + x`; the positions of the points `(x, x)` are the
diagonal positions, and the up-neighbour of the position of `(x, y)` is the position of
`(x, y + 1)`. Five properties of a set `D` of natural numbers and a map `u : ℕ → ℕ` force `D` to
be the set of diagonal positions and `u` to be the up-neighbour map. This file states that
result as a wanted statement.

## Main statements

* `diag_eq_and_up_eq_of_up_neighbour_properties`: the wanted statement.

## References

* D. Bresolin, A. Kurucz, E. Muñoz-Velasco, V. Ryzhikov, G. Sciavicco and M. Zakharyaschev,
  *Horn fragments of the Halpern–Shoham interval temporal logic*, ACM Transactions on
  Computational Logic 18(3), 2017 (not read; unverified), read as arXiv:1604.03515v5.
-/

public section

namespace Cslib.Logic.OctantEnumerationUpNeighboursWanted

/-- **The up-neighbour properties determine the enumeration of the octant grid (wanted).** Let
`D ⊆ ℕ` and `u : ℕ → ℕ` be such that `0 ∈ D` and `u 0 = 1`; `u n + 1 ∈ D` whenever `n ∈ D`; no
value of `u` lies in `D`; `u (n + 1) = u n + 1` whenever `n ∉ D`; and `u (n + 1) = u n + 2`
whenever `n ∈ D`. Then `D` is the set of the numbers `y (y + 3) / 2`, the positions of the
diagonal points `(y, y)` in the line-by-line listing of the points `(x, y)` with `x ≤ y`, and `u`
sends the position `y (y + 1) / 2 + x` of each such point `(x, y)` to the position
`(y + 1) (y + 2) / 2 + x` of the point `(x, y + 1)` above it.

Source: D. Bresolin, A. Kurucz, E. Muñoz-Velasco, V. Ryzhikov, G. Sciavicco and
M. Zakharyaschev, *Horn fragments of the Halpern–Shoham interval temporal logic*, ACM
Transactions on Computational Logic 18(3), 2017 (not read; unverified), read as
arXiv:1604.03515v5: the enumeration of Fig. 7 (§4.1, p. 14), and properties (a.1)–(a.5) and
Claim 4.6 within the proof given for Theorem 4.3 (pp. 22–23), for an infinite enumeration. -/
theorem_wanted diag_eq_and_up_eq_of_up_neighbour_properties (D : Set ℕ) (u : ℕ → ℕ)
    (h₁ : 0 ∈ D ∧ u 0 = 1) (h₂ : ∀ n, n ∈ D → u n + 1 ∈ D)
    (h₃ : ∀ n m, n = u m → n ∉ D) (h₄ : ∀ n, n ∉ D → u (n + 1) = u n + 1)
    (h₅ : ∀ n, n ∈ D → u (n + 1) = u n + 2) :
    D = {n | ∃ y, n = y * (y + 3) / 2} ∧
      ∀ x y, x ≤ y → u (y * (y + 1) / 2 + x) = (y + 1) * (y + 2) / 2 + x

end Cslib.Logic.OctantEnumerationUpNeighboursWanted
