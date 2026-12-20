/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Splitting a sum by greatest common divisor

Partition the interval by the greatest common divisor with its upper endpoint. Each fiber is
indexed by the coprime quotients obtained after dividing out that divisor.

## References

The proof follows the change of variables in O. Bordellès and L. Tóth, *Mean Values of the
Product of an Integer and Its Modular Inverse*, INTEGERS 24 (2024), Article A33, Lemma 5, p. 7.
-/

namespace MetaMathlibExt

open Finset

/-- **Splitting a sum by greatest common divisor.** For every function
$f : \mathbb{N} \to \mathbb{C}$ and every natural number $n$,
$$\sum_{k=1}^{n} f(k) = \sum_{d \mid n} \sum_{1 \le h \le n/d,\ \gcd(n/d, h) = 1} f(hd).$$

Here $d$ runs over the positive divisors of $n$, and $0$ is taken to have none, so for $n = 0$
both sides are empty sums.

Source: O. Bordellès and L. Tóth, *Mean Values of the Product of an Integer and Its Modular
Inverse*, INTEGERS 24 (2024), Article A33, Lemma 5. -/
public theorem sum_Icc_eq_sum_divisors_coprime (f : ℕ → ℂ) (n : ℕ) :
    ∑ k ∈ Icc 1 n, f k =
      ∑ d ∈ n.divisors, ∑ h ∈ Icc 1 (n / d) with Nat.Coprime (n / d) h, f (h * d) := by
  by_cases hn : n = 0
  · subst n
    simp [Nat.divisors_zero]
  let fiber (d : ℕ) : Finset ℕ := (Icc 1 (n / d)).filter (Nat.Coprime (n / d))
  have gcd_mul (p : Σ _ : ℕ, ℕ) (hp : p ∈ n.divisors.sigma fiber) :
      Nat.gcd n (p.2 * p.1) = p.1 := by
    obtain ⟨hd, hh⟩ := mem_sigma.mp hp
    have hc : Nat.gcd (n / p.1) p.2 = 1 := (mem_filter.mp hh).2
    have hd' := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
    calc
      Nat.gcd n (p.2 * p.1) = Nat.gcd ((n / p.1) * p.1) (p.2 * p.1) :=
        congrArg (fun k => Nat.gcd k (p.2 * p.1)) hd'.symm
      _ = p.1 := by rw [Nat.gcd_mul_right, hc, Nat.one_mul]
  calc
    ∑ k ∈ Icc 1 n, f k = ∑ p ∈ n.divisors.sigma fiber, f (p.2 * p.1) := by
      symm
      refine sum_bij (fun p _ => p.2 * p.1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro p hp
        obtain ⟨hd, hh⟩ := mem_sigma.mp hp
        obtain ⟨hlo, hhi⟩ := mem_Icc.mp (mem_filter.mp hh).1
        have hd' := Nat.pos_of_mem_divisors hd
        exact mem_Icc.mpr ⟨Nat.mul_pos hlo hd', (Nat.le_div_iff_mul_le hd').mp hhi⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have hfirst := (gcd_mul p₁ hp₁).symm.trans
          ((congrArg (Nat.gcd n) heq).trans (gcd_mul p₂ hp₂))
        obtain ⟨d, j⟩ := p₁
        obtain ⟨e, k⟩ := p₂
        change d = e at hfirst
        subst e
        have hj : j = k := Nat.eq_of_mul_eq_mul_right
          (Nat.pos_of_mem_divisors (mem_sigma.mp hp₁).1) heq
        subst k
        rfl
      · intro k hk
        obtain ⟨hlo, hhi⟩ := mem_Icc.mp hk
        have hpos : 0 < Nat.gcd n k := Nat.gcd_pos_of_pos_right n hlo
        have hmul : k / Nat.gcd n k * Nat.gcd n k = k :=
          Nat.div_mul_cancel (Nat.gcd_dvd_right n k)
        refine ⟨⟨Nat.gcd n k, k / Nat.gcd n k⟩, mem_sigma.mpr ⟨?_, ?_⟩, hmul⟩
        · exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left n k, hn⟩
        · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_gcd_pos_of_pos_right n hlo,
            (Nat.le_div_iff_mul_le hpos).mpr (hmul.trans_le hhi)⟩,
            Nat.gcd_div_gcd_div_gcd_of_pos_right hlo⟩
    _ = _ := sum_sigma n.divisors fiber (fun p => f (p.2 * p.1))

end MetaMathlibExt
