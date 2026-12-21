/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Combinatorics.EquiangularLinesFixedAngleWanted

/-!
# Neumann's restriction on the angle of a large line system
-/

open MathlibExt.Combinatorics.EquiangularLinesFixedAngleWanted.EquiangularLinesFixedAngle

namespace EuclideanGeometry

/-- **Neumann's odd reciprocal condition.** In real Euclidean dimension `d ≥ 1`, let `E`
consist of unit vectors whose pairwise inner products off the diagonal have absolute value
`α`. Suppose their real spans are pairwise distinct, so each line through the origin is
represented at most once. If the number of representatives exceeds `2 * d`, then `α = 1 / k`
for a positive odd integer `k`. The strict bound on `ncard` excludes infinite sets, for
which `ncard` is zero.

Source: [G. Greaves, J. H. Koolen, A. Munemasa and F. Szöllősi, *Equiangular lines in
Euclidean spaces* (§1, p. 1; §2, Theorem 2.2(b), p. 3)][greaves2015equiangularv3]. -/
public theorem_wanted neumann_odd_reciprocal {d : ℕ} (hd : 1 ≤ d) {α : ℝ}
    (E : EquiangularLines α d)
    (hlines : E.carrier.Pairwise fun x y ↦ Submodule.span ℝ {x} ≠ Submodule.span ℝ {y})
    (hcard : 2 * d < E.carrier.ncard) :
    ∃ k : ℤ, 0 < k ∧ Odd k ∧ α = 1 / (k : ℝ)

end EuclideanGeometry
