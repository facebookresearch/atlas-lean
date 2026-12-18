/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.UnitCircleReciprocal

open Polynomial

#print axioms reciprocal_even_of_unit_circle_root

example {p : ℚ[X]} (hp : Irreducible p) (hd : 1 < p.natDegree) (ho : Odd p.natDegree)
    {z : ℂ} (hz : ‖z‖ = 1) : aeval z p ≠ 0 := fun h ↦
  (Nat.not_even_iff_odd.mpr ho) (reciprocal_even_of_unit_circle_root hp hd hz h).2
