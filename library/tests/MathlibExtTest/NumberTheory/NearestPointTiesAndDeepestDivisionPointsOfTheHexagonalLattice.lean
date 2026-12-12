/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NearestPointTiesAndDeepestDivisionPointsOfTheHexagonalLattice

example :
    let n := 4
    let d (p : Fin n × Fin n) (z : ℤ × ℤ) :=
      let a : ℤ := p.1.val - (n : ℤ) * z.1
      let b : ℤ := p.2.val - (n : ℤ) * z.2
      a ^ 2 + a * b + b ^ 2
    Nat.card {p : Fin n × Fin n // Nat.card {z : ℤ × ℤ | ∀ w, d p z ≤ d p w} = 2} = 3 :=
  (MetaMathlibExt.hexagonal_nearest_ties_and_deepest_division_points 4 (by decide)).2.1

#check MetaMathlibExt.hexagonal_nearest_ties_and_deepest_division_points
