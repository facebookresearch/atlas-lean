/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Weighted sums over gcd classes and their harmonic mean

## References

* L. Tóth, *Proofs, generalizations and analogs of Menon's identity*, (3.9).
* L. Tóth, *A Survey of Gcd-Sum Functions*, (4).
-/

namespace Nat
open Finset

/-- **Weighted gcd classes.** For $n>0$ and any weights $f(d)$ in an additive commutative
monoid, summing $f(\gcd(n,a))$ over a complete residue system gives the sum of
$\varphi(n/d)f(d)$ over the positive divisors $d$ of $n$.

Source: L. Tóth, [*Proofs, generalizations and analogs of Menon's identity*](https://arxiv.org/pdf/2110.07271v1), §3.2, (3.9), p. 24; the proof groups terms and requires only addition. -/
public theorem sum_gcd_weights {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : n ≠ 0) (f : ℕ → M) :
    ∑ a ∈ range n, f (n.gcd a) = ∑ d ∈ n.divisors, (n/d).totient • f d := by
  have hm (a : ℕ) (_ : a ∈ range n) : n.gcd a ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left .., hn⟩
  rw [← sum_fiberwise_of_maps_to' hm f]
  apply sum_congr rfl
  intro d hd
  rw [sum_const, ← Nat.totient_div_of_dvd (Nat.dvd_of_mem_divisors hd)]

/-- **Harmonic mean of gcds.** For $n>0$, the harmonic mean of $\gcd(n,a)$ over one complete
residue system is $n^2/\sum_{d\mid n} d\varphi(d)$, as an equality of rational numbers.

Source: L. Tóth, [*A Survey of Gcd-Sum Functions*](https://cs.uwaterloo.ca/journals/JIS/VOL13/Toth/toth10.pdf), §1, (4), p. 2. -/
public theorem harmonicMean_gcd {n : ℕ} (hn : 0 < n) :
    (n : ℚ) / (∑ a ∈ range n, ((n.gcd a : ℚ)⁻¹)) =
      (n : ℚ)^2 / ∑ d ∈ n.divisors, (d : ℚ) * d.totient := by
  have hsum : (n : ℚ) * (∑ a ∈ range n, ((n.gcd a : ℚ)⁻¹)) =
      ∑ d ∈ n.divisors, (d : ℚ) * d.totient := by
    rw [sum_gcd_weights hn.ne' (fun d => (d : ℚ)⁻¹), mul_sum,
      ← Nat.sum_div_divisors n (fun d => (d : ℚ) * d.totient)]
    apply sum_congr rfl
    intro d hd
    rw [nsmul_eq_mul]
    have hfac : (n : ℚ) = ((n / d : ℕ) : ℚ) * d := by
      exact_mod_cast (Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)).symm
    have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
    calc
      _ = (((n / d : ℕ) : ℚ) * d) * (((n/d).totient : ℚ) * (d : ℚ)⁻¹) := by
        nth_rw 1 [hfac]
      _ = _ := by field_simp
  rw [← hsum, sq, mul_div_mul_left _ _ (by exact_mod_cast hn.ne' : (n : ℚ) ≠ 0)]

end Nat
