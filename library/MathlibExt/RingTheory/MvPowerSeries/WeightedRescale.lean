/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

/-
Adapted from eth/proof/rates/GeneralPieces/GenF/Exp.lean in
https://github.com/anthropics/formal-math/tree/16a5ce41304fcdaea4e0be7c132e1c361dc26da5.
Modifications (c) 2026 Meta Platforms, Inc. and affiliates:
express weighted coefficient scaling through Mathlib's canonical coefficient
map and multivariate power-series rescaling homomorphisms.
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Substitution

/-!
# Weighted rescaling of multivariate power series

An additive weight on monomials determines the variable scalars needed by
`MvPowerSeries.rescale`.  The coefficient formula below identifies this
canonical ring homomorphism, after mapping rational coefficients, with the
weighted coefficient scaling used in the source development.
-/

@[expose] public section

namespace MvPowerSeries

/-- Mapping rational coefficients and rescaling variable `i` by
`ε ^ wt (Finsupp.single i 1)` multiplies coefficient `d` by `ε ^ wt d`. -/
theorem coeff_rescale_map_of_weight {X R : Type*} [CommRing R] [Algebra ℚ R]
    (wt : (X →₀ ℕ) →+ ℕ) (ε : R) (q : MvPowerSeries X ℚ) (d : X →₀ ℕ) :
    coeff d
        (rescale (fun i => ε ^ wt (Finsupp.single i 1))
          (map (algebraMap ℚ R) q)) =
      algebraMap ℚ R (coeff d q) * ε ^ wt d := by
  rw [coeff_rescale, coeff_map, mul_comm]
  congr 1
  simp only [Finsupp.prod, ← pow_mul', Finset.prod_pow_eq_pow_sum, ← smul_eq_mul,
    ← map_nsmul, Finsupp.smul_single_one, ← map_sum]
  exact congrArg (fun x => ε ^ wt x) (Finsupp.sum_single d)

/-- A series has the weighted coefficients of `q` exactly when it is the
canonical coefficient map of `q` followed by the corresponding rescaling. -/
theorem eq_rescale_map_of_weight_iff {X R : Type*} [CommRing R] [Algebra ℚ R]
    (wt : (X →₀ ℕ) →+ ℕ) (ε : R) (q : MvPowerSeries X ℚ) (w : MvPowerSeries X R) :
    w = rescale (fun i => ε ^ wt (Finsupp.single i 1)) (map (algebraMap ℚ R) q) ↔
      ∀ d, coeff d w = algebraMap ℚ R (coeff d q) * ε ^ wt d := by
  constructor
  · rintro rfl d
    exact coeff_rescale_map_of_weight wt ε q d
  · intro h
    ext d
    rw [h d, coeff_rescale_map_of_weight]

end MvPowerSeries
