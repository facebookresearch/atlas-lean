/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CrossedEndomorphismLatticesAtDyadicConductors
public meta import MathlibExt.NumberTheory.CrossedEndomorphismLatticesAtDyadicConductors

open MetaMathlibExt.GrossDyadicCrossed

-- `factors` for `(T, N) = (1, -1)` at `e = 2`: `u = 4`, `v = -16`, `g = 2`, `|u² - 4v| / g = 40`.
#guard (List.finRange 4).map (factors 0 2) == [1, 1, 2, 40]
-- `factors` for `(T, N) = (0, 1)` at `e = 1`: `u = 0`, `v = 4`, `g = 2`, `|u² - 4v| / g = 8`.
#guard (List.finRange 4).map (factors 1 1) == [1, 1, 2, 8]

-- One column of `A`: the generator `ω` applied to `1` and `ω`, for `(T, N) = (1, 0)` at `e = 0`.
#guard (List.finRange 4).map (fun i => A 2 0 i 1) == [0, 0, 1, 1]

-- The product `leftC * A * rightC` is `diag` for a small case of each family.
#guard (List.finRange 4).all fun i => (List.finRange 4).all fun j =>
  (leftC 0 2 * A 0 2 * rightC 0 2) i j == diag 0 2 i j
#guard (List.finRange 4).all fun i => (List.finRange 4).all fun j =>
  (leftC 1 1 * A 1 1 * rightC 1 1) i j == diag 1 1 i j
#guard (List.finRange 4).all fun i => (List.finRange 4).all fun j =>
  (leftC 2 0 * A 2 0 * rightC 2 0) i j == diag 2 0 i j

-- `classOf` sends a column of `A` to zero.
#guard (List.finRange 4).all fun i => classOf 0 2 (fun j => A 0 2 j 3) i == 0

#print axioms MetaMathlibExt.three_crossed_endomorphism_lattices_at_dyadic_conductors
