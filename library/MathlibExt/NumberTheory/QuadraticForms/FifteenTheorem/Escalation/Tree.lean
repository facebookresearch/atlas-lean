/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Defs

/-!
# The fifteen theorem: the escalators of dimension at most three

The canonical Gram matrices of the escalators of dimensions one, two and three (one, two and
nine of them), each with its truant, the least positive integer it does not represent, and the
bounds `b i = ⌊√(C i i * t)⌋` of the box of columns allowed by Cauchy–Schwarz when escalating
by a vector of norm `t`. The lower bound of coordinate `i` is `0` when row `i` of `C` vanishes
off the diagonal: changing the sign of the `i`-th vector keeps `C` and makes the column entry
nonnegative. Generated data; the escalation certificate checks it.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FifteenTheorem

/-- The canonical Gram matrices of the escalators of dimension 1. -/
def escalators1 : List (List (List ℤ)) :=
  [[[1]]]

/-- The truants of `escalators1`. -/
def truants1 : List ℤ :=
  [2]

/-- The Cauchy–Schwarz box bounds of `escalators1`. -/
def boxBounds1 : List (List ℕ) :=
  [[1]]

/-- The lower box bounds of `escalators1`. -/
def boxLower1 : List (List ℕ) :=
  [[0]]

/-- The canonical Gram matrices of the escalators of dimension 2. -/
def escalators2 : List (List (List ℤ)) :=
  [[[1, 0], [0, 2]], [[1, 0], [0, 1]]]

/-- The truants of `escalators2`. -/
def truants2 : List ℤ :=
  [5, 3]

/-- The Cauchy–Schwarz box bounds of `escalators2`. -/
def boxBounds2 : List (List ℕ) :=
  [[2, 3], [1, 1]]

/-- The lower box bounds of `escalators2`. -/
def boxLower2 : List (List ℕ) :=
  [[0, 0], [0, 0]]

/-- The canonical Gram matrices of the escalators of dimension 3. -/
def escalators3 : List (List (List ℤ)) :=
  [[[1, 0, 0], [0, 2, 0], [0, 0, 5]], [[1, 0, 0], [0, 2, -1], [0, -1, 5]],
    [[1, 0, 0], [0, 2, 0], [0, 0, 3]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
    [[1, 0, 0], [0, 2, 0], [0, 0, 4]], [[1, 0, 0], [0, 2, -1], [0, -1, 4]],
    [[1, 0, 0], [0, 2, 0], [0, 0, 2]], [[1, 0, 0], [0, 1, 0], [0, 0, 2]],
    [[1, 0, 0], [0, 1, 0], [0, 0, 3]]]

/-- The truants of `escalators3`. -/
def truants3 : List ℤ :=
  [10, 7, 10, 7, 14, 7, 7, 14, 6]

/-- The Cauchy–Schwarz box bounds of `escalators3`. -/
def boxBounds3 : List (List ℕ) :=
  [[3, 4, 7], [2, 3, 5], [3, 4, 5], [2, 2, 2], [3, 5, 7], [2, 3, 5], [2, 3, 3], [3, 3, 5],
    [2, 2, 4]]

/-- The lower box bounds of `escalators3`. -/
def boxLower3 : List (List ℕ) :=
  [[0, 0, 0], [0, 3, 5], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 3, 5], [0, 0, 0], [0, 0, 0],
    [0, 0, 0]]

end MathlibExt.NumberTheory.FifteenTheorem
