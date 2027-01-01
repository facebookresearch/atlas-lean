/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.RegularOverpartitionDyadicDensity.PrimeOperators
public import MathlibExt.Combinatorics.Enumerative.RegularOverpartitionDyadicDensity.PeriodicSieve

/-!
# Density for regular overpartitions of level three times a power of two

The signed theta product gives the required coefficient congruence. Its integral
expansion reduces to one, so the prime operator bound applies. The density estimate
counts the indices with sufficiently many prime factors occurring once.
-/

namespace MetaMathlibExt

open scoped Topology

/--
**Almost all $3 \cdot 2^\alpha$-regular overpartition counts are divisible by $2^j$.** Write
$A_\ell(m)$ for the number of overpartitions of $m$ none of whose parts is divisible by $\ell$.
Let $\alpha \ge 1$ and $j \ge \alpha + 1$ be natural numbers. Then the number of natural numbers
$n$ with $0 \le n \le X$ and $2^j \mid A_{3 \cdot 2^\alpha}(n)$, divided by $X$, tends to $1$ as
the natural number $X$ tends to infinity.

Source: Murugan P and Fathima S. N, *Arithmetic Density of Certain ℓ-Regular Overpartitions*,
INTEGERS 25 (2025), Article A3, Theorem 3.
-/
public theorem regularOverpartition_three_mul_two_power_density
    (j α : ℕ) (hα : 1 ≤ α) (hja : α + 1 ≤ j) :
    Filter.Tendsto
      (fun X : ℕ =>
        (((Finset.range (X + 1)).filter
          (fun n =>
            2 ^ j ∣ regularOverpartitionCount (3 * 2 ^ α) n)).card : ℝ) /
          (X : ℝ))
      Filter.atTop (𝓝 1) := by
  let M := 2 ^ (α + 4)
  let m := 2 ^ (j - 2)
  have hm : 0 < m := by dsimp [m]; positivity
  have hs : 4 * m = 2 ^ j := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, show m = 2 ^ (j - 2) from rfl, ← pow_add]
    congr 1
    omega
  have hN : 16 * (3 * 2 ^ α) ∣ 3 * M := by
    apply dvd_of_eq
    dsimp only [M]
    rw [pow_add]
    ring
  have : NeZero M := ⟨by dsimp [M]; positivity⟩
  obtain ⟨ε, F, hF, hA⟩ := RegularOverpartitionDyadicDensity.signedProduct_form hα hN hm hs
  obtain ⟨B, hB⟩ := RegularOverpartitionDyadicDensity.simple_prime_divisibility
    (M := M) (k := 2 * m) ⟨α + 4, rfl⟩ (by positivity) ε F hF _ hA
    (RegularOverpartitionDyadicDensity.signedProduct_unit _ _ _).2
  refine RegularOverpartitionDyadicDensity.simple_prime_density (j * B) _ ?_
  intro n P hc hp
  have hd := hB j n P hc hp
  have he := RegularOverpartitionDyadicDensity.signedProduct_congr (3 * 2 ^ α) (by positivity) j n
  have h := dvd_sub hd ((pow_dvd_pow (2 : ℤ) (Nat.le_succ j)).trans he)
  rw [sub_sub_cancel] at h
  exact_mod_cast h

end MetaMathlibExt
