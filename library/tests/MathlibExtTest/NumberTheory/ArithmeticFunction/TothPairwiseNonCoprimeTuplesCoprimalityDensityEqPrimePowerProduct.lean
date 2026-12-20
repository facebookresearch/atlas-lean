/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.TothPairwiseNonCoprimeTuplesCoprimalityDensityEqPrimePowerProduct

open Finset MetaMathlibExt

namespace MathlibExtTest

private def edge : Finset (Fin 2 × Fin 2) := {(0, 1)}

-- A single coprime pair has the classical Euler product.
example :
    (∏' p : Nat.Primes, (1 - 1 / ((p : ℕ) : ℝ)) ^ 2 *
      ∑' ν : Fin 2 → ℕ, (coprimalityIndicator edge (fun i => (p : ℕ) ^ ν i) : ℝ) /
        ((p : ℕ) : ℝ) ^ (∑ i, ν i)) =
      ∏' p : Nat.Primes, (1 - 1 / ((p : ℕ) : ℝ) ^ 2) := by
  rw [← coprimalityDensity_eq_prime_power_product (by decide) edge (by decide)]
  rw [coprimalityDensity_eq_edge_subset_product]
  apply tprod_congr
  intro p
  have hpowerset : edge.powerset = {∅, edge} := by decide
  have hvertices :
      (univ.filter fun i : Fin 2 => ∃ e ∈ edge, e.1 = i ∨ e.2 = i).card = 2 := by decide
  rw [hpowerset, sum_insert (by decide), sum_singleton, hvertices]
  simp [edge, sub_eq_add_neg, div_eq_mul_inv]

-- At p = 2, exponents (0, 3) contribute and exponents (1, 3) are excluded.
example :
    coprimalityIndicator edge (fun i => 2 ^ (![0, 3] : Fin 2 → ℕ) i) = 1 ∧
      coprimalityIndicator edge (fun i => 2 ^ (![1, 3] : Fin 2 → ℕ) i) = 0 := by
  decide

end MathlibExtTest
