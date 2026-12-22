/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Diagonal enumeration of the quadrant grid
-/

module

public import Mathlib.Data.Nat.Pairing

/-!
# Diagonal enumeration of the quadrant grid

The enumeration is defined by recursion on the index: it starts at `(0, 0)`, moves from a wall
point `(0, j)` to `(j + 1, 0)`, and otherwise steps from `(i + 1, j)` to `(i, j + 1)`.
-/

@[expose] public section

namespace MathlibExt.Logic.DiagonalEnumerationWanted

/-- The diagonal enumeration `pair : ℕ → ℕ × ℕ` of the quadrant grid, defined by
`pair 0 = (0, 0)`, `pair (n + 1) = (j + 1, 0)` when `pair n = (0, j)`, and
`pair (n + 1) = (i, j + 1)` when `pair n = (i + 1, j)`.

Source: D. Gabelaia, A. Kurucz, F. Wolter and M. Zakharyaschev, "Products of
'transitive' modal logics", Journal of Symbolic Logic 70(3):993-1021, 2005,
doi:10.2178/jsl/1122038925, authors' copy https://kuag19.github.io/homepage/prod.pdf
§5.1, pp. 14-15 (recursion, inverse, wall and left-neighbor indices; Fig. 2) and §5.3,
pp. 21-22 (regions `plane_n`); A. Kurucz, "Combining modal logics", Handbook of Modal
Logic, Elsevier, 2007, pp. 869-924, author's copy
https://kuag19.github.io/homepage/combi.pdf §3.4, p. 38 (Fig. 6 and the enumeration)
and p. 40 (initial regions). -/
public def pair : {f : ℕ → ℕ × ℕ //
  f 0 = (0, 0) ∧
  (∀ (n j : ℕ), f n = (0, j) → f (n + 1) = (j + 1, 0)) ∧
  ∀ (n i j : ℕ), f n = (i + 1, j) → f (n + 1) = (i, j + 1)} :=
  ⟨fun n => Nat.rec (motive := fun _ => ℕ × ℕ) (0, 0)
      (fun _ p => match p with
        | (0, j) => (j + 1, 0)
        | (i + 1, j) => (i, j + 1)) n,
    rfl,
    fun n j h => by
      simp only at h ⊢
      rw [h],
    fun n i j h => by
      simp only at h ⊢
      rw [h]⟩

end MathlibExt.Logic.DiagonalEnumerationWanted
