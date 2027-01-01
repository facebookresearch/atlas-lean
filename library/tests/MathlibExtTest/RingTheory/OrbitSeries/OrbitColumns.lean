/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.OrbitSeries.OrbitColumns

open MathlibExt.OrbitSeries MvPolynomial

variable {p n : ℕ} {G : Subgroup (GL (Fin n) (ZMod p))}

-- Projection onto the identity recovers the polynomial, including in zero variables.
example : Function.Injective (column G) := by
  intro a b h
  exact (substBy_one (G := G) a).symm.trans ((congrFun h 1).trans (substBy_one b))

-- Squaring removes the sign without an assumption on the characteristic.
example [Fintype G] [DecidableEq G] (b : G → MvPolynomial (Fin n) (ZMod p)) :
    (orbitMatrix b).det ^ 2 ∈ fixedRing G := by
  rw [pow_two]
  exact orbit_det_mul_mem b b
