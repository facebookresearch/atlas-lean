/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The Meta notice covers integration/adaptation changes and freshly written documentation.
Original software notices retain their own scope; no software license is assigned to
website or paper prose. Exact source excerpts are kept in private review evidence.
-/

module

public import MathlibExt.NumberTheory.AperySumsDefs
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
import MathlibExt.NumberTheory.OeisA357960.Products
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime

/-!
# The Apéry power product at primes

Peter Bala's first conjecture for OEIS A357960 follows by cancellation of the linear
corrections to the two Apéry sums; their quadratic terms vanish modulo $p^5$.

## References

* [P. Bala, *A357960* (Comments, Conjecture 1)][oeisA357960].
-/

@[expose] public section

namespace MathlibExt.NumberTheory.OeisA357960Wanted

open MathlibExt.NumberTheory.AperySumsWanted

/-- 0 at n = 0, otherwise aperyZetaThree(n − 1)⁵·aperyZetaTwo(n)⁶. -/
def aperyPowerProduct (n : ℕ) : ℕ :=
  if n = 0 then 0 else aperyZetaThree (n - 1) ^ 5 * aperyZetaTwo n ^ 6

/-- Conjecture 1 of OEIS A357960: for every prime p ≥ 3, a(p) ≡ a(1) (mod p⁵). -/
@[nolint defsWithUnderscore]
def apery_power_product_prime_congruence : Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p →
    Nat.ModEq (p ^ 5) (aperyPowerProduct p) (aperyPowerProduct 1)

/-- Conjecture 1 of OEIS A357960: for every prime p ≥ 3, a(p) ≡ a(1) (mod p⁵).

Moved from `OpenConjectures/NumberTheory/OeisA357960`. -/
theorem apery_power_product_prime_congruence_holds : apery_power_product_prime_congruence := by
  intro p hp h3
  by_cases h7 : 7 ≤ p
  · obtain ⟨a, hb, ha⟩ := AperyCongruences.linear_corrections hp h7
    have h5 : (p : ZMod (p ^ 5)) ^ 5 = 0 := by exact_mod_cast ZMod.natCast_self (p ^ 5)
    have hu : IsUnit (2 : ZMod (p ^ 5)) := (ZMod.isUnit_iff_coprime 2 _).mpr
      ((Nat.coprime_of_lt_prime (by decide) (by omega) hp).symm.pow_right 5)
    have ha' : 2 * (aperyZetaTwo p : ZMod (p ^ 5)) = 6 - 5 * ((p : ZMod (p ^ 5)) ^ 3 * a) := by
      linear_combination ha
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [show aperyPowerProduct 1 = 729 by decide]
    unfold aperyPowerProduct
    rw [ite_eq_right hp.ne_zero]
    push_cast
    apply (hu.pow 6).mul_right_inj.mp
    rw [show (2 : ZMod (p ^ 5)) ^ 6 *
        ((aperyZetaThree (p - 1) : ZMod (p ^ 5)) ^ 5 * (aperyZetaTwo p : ZMod (p ^ 5)) ^ 6) =
        (aperyZetaThree (p - 1) : ZMod (p ^ 5)) ^ 5 * (2 * (aperyZetaTwo p : ZMod (p ^ 5))) ^ 6
          by ring, hb, ha']
    grind only
  · have hcases : p = 3 ∨ p = 5 := by
      interval_cases p <;> first | decide | norm_num at hp
    rcases hcases with rfl | rfl <;> decide

end MathlibExt.NumberTheory.OeisA357960Wanted
