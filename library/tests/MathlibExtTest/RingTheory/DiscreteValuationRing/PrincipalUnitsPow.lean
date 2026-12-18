/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.DiscreteValuationRing.PrincipalUnitsPow
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Tests for `p`-th powers of principal units

The two cases in `ℤ_[p]`, where `(p) = 𝔪 ^ 1`, and the elementwise form of the `p`-th root.
-/

open IsLocalRing IsDiscreteValuationRing

/-- In `ℤ_[p]` with `p` odd, `e = 1 < (p - 1) n` for every `n ≥ 1`, so `U_n ^ p = U_{n + 1}`. -/
example (p : ℕ) [Fact p.Prime] (hp2 : 2 < p) {n : ℕ} (hn : 1 ≤ n) :
    (principalUnits ℤ_[p] n).map (powMonoidHom p) = principalUnits ℤ_[p] (n + 1) := by
  have hpe : Ideal.span {(p : ℤ_[p])} = maximalIdeal ℤ_[p] ^ 1 := by
    rw [pow_one, PadicInt.maximalIdeal_eq_span_p]
  refine map_pow_principalUnits_eq (Fact.out : p.Prime) hpe ?_
  calc 1 < 2 * 1 := by norm_num
    _ ≤ (p - 1) * n := Nat.mul_le_mul (by omega) hn

/-- In `ℤ_[2]`, `(2 - 1) · 1 ≤ 1`, so squares of `U_1` lie in `U_2`. -/
example : (principalUnits ℤ_[2] 1).map (powMonoidHom 2) ≤ principalUnits ℤ_[2] (2 * 1) := by
  have hpe : ((2 : ℕ) : ℤ_[2]) ∈ maximalIdeal ℤ_[2] ^ 1 := by
    rw [pow_one, PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self _
  exact IsLocalRing.map_pow_principalUnits_le_mul Nat.prime_two hpe le_rfl

/-- The elementwise `p`-th root, for a complete discrete valuation ring. -/
example {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [IsAdicComplete (maximalIdeal B) B] {p e n : ℕ} (hp : p.Prime)
    (hpe : Ideal.span {(p : B)} = maximalIdeal B ^ e) (hn : e < (p - 1) * n) {z : Bˣ}
    (hz : z ∈ principalUnits B (n + e)) : ∃ u ∈ principalUnits B n, u ^ p = z :=
  exists_pow_eq_of_mem_principalUnits hp hpe hn hz
