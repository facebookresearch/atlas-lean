/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Basic

/-!
# No exponent greater than one divides its Mersenne number

## References

* Keith Conrad, [*Orders of units in modular arithmetic*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/ordersmodm.pdf),
  16 February 2025 version, §4, Theorem 4.4, p. 6.
-/

namespace Nat

/-- **No exponent greater than one divides its Mersenne number.**
For every natural number $n>1$, $n$ does not divide $2^n-1$.

Source: Keith Conrad, *Orders of units in modular arithmetic*, §4, Theorem 4.4, p. 6. -/
public theorem not_dvd_two_pow_self_sub_one {n : ℕ} (hn : 1 < n) : ¬ n ∣ 2 ^ n - 1 := by
  intro hd
  let p := n.minFac
  have hp : p.Prime := minFac_prime hn.ne'
  let : Fact p.Prime := ⟨hp⟩
  have hmod : 1 ≡ 2 ^ n [MOD p] :=
    (modEq_iff_dvd' (Nat.one_le_two_pow (n := n))).2 ((minFac_dvd n).trans hd)
  have hpow : (2 : ZMod p) ^ n = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).2 hmod.symm
  have hne : (2 : ZMod p) ≠ 0 := by
    intro h
    simp [h, zero_pow (by omega : n ≠ 0)] at hpow
  have hd₁ := orderOf_dvd_of_pow_eq_one hpow
  have hd₂ := ZMod.orderOf_dvd_card_sub_one hne
  have hlt : orderOf (2 : ZMod p) < p :=
    lt_of_le_of_lt (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hd₂) (Nat.sub_lt hp.pos one_pos)
  have hord : orderOf (2 : ZMod p) = 1 := by
    have := Nat.pos_of_dvd_of_pos hd₁ (by omega : 0 < n)
    by_contra! h
    exact hlt.not_ge (minFac_le_of_dvd (by omega) hd₁)
  simpa [← one_add_one_eq_two] using orderOf_eq_one_iff.mp hord

end Nat
