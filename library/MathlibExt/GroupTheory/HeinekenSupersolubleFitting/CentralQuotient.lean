/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HeinekenSupersolubleFitting.Central
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Equality of coordinate representatives modulo the center
-/

@[expose] public section

namespace HeinekenWitness.Key

open Subgroup

/-- The quotient of the coordinate group by its center. -/
abbrev PQ := P ⧸ center P
/-- Projection of the eleven-group onto its central quotient. -/
abbrev toPQ : P →* PQ := QuotientGroup.mk' _

namespace CentralQuotient

/-- Two tuples give the same central coset exactly when their short coordinates and reduced long
coordinates agree. -/
theorem coset_eq {x y : P} : toPQ x = toPQ y ↔
    x.b = y.b ∧ x.d = y.d ∧ x.e = y.e ∧ red x.t = red y.t := by
  constructor
  · intro h
    have hk : x⁻¹ * y ∈ center P := (QuotientGroup.eq_one_iff _).mp (by
      change toPQ (x⁻¹ * y) = 1; rw [map_mul, map_inv, h, inv_mul_cancel])
    rw [center_P] at hk
    obtain ⟨a, ha⟩ := hk
    have hy : y = product x (zP a.toAdd) := (inv_mul_eq_iff_eq_mul.mp ha.symm)
    rw [hy]; simp [product, zP, bump]
  · rintro ⟨hb, hd, he, hr⟩
    obtain ⟨a, ha⟩ := central_preimage (y.t - x.t) (by rw [map_sub, hr, sub_self])
    have hy : y = x * zP a := by
      change y = product x (zP a)
      ext <;> simp [product, zP, bump, hb, hd, he, ha, ← hr]
    have hz : toPQ (zP a) = 1 := (QuotientGroup.eq_one_iff _).mpr (center_P.symm ▸
      (show zP a ∈ lineP.range from ⟨Multiplicative.ofAdd a, rfl⟩))
    rw [hy, map_mul, hz, mul_one]

end CentralQuotient

end HeinekenWitness.Key
