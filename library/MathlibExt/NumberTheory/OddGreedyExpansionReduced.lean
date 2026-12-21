/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Factorization.Defs
public import MathlibExt.NumberTheory.OddGreedyExpansion

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Root
import Mathlib.Tactic.Linarith

/-!
# Two-term odd greedy expansions of reduced fractions

For coprime natural numbers $a$ and $b$, the odd greedy expansion of $a/b$ has two terms exactly
when $a$ is even and $b = a\,\operatorname{ceilRoot}_2(r)(1+2t)-r$ for a natural number $t$ and
$0 < r < 2a$ coprime to $2a$. Here the ceiling root rounds up each prime exponent after halving it.
When $a=0$ or $b=0$, neither side holds.

## References

* Joel Louwsma and Joseph Martino, *Rational Numbers with Two-Term Odd Greedy Expansion*,
  INTEGERS 25 (2025), Article A46, pp. 1–7, Proposition 1, Lemma 2, Theorem 3 (proof),
  and Corollary 5, <https://doi.org/10.5281/zenodo.15536292>.
-/

namespace MathlibExt.NumberTheory.OddGreedyExpansionWanted

private theorem ceilRoot_two_eq_prod {r : ℕ} (hr : 0 < r) :
    Nat.ceilRoot 2 r = ∏ p ∈ r.primeFactors, p ^ ((padicValNat p r + 1) / 2) := by
  rw [Nat.ceilRoot, ite_eq_right (by simp [hr.ne']), Nat.prod_factorization_eq_prod_primeFactors]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [Nat.factorization_def r (Nat.prime_of_mem_primeFactors hp), Nat.padicValNat_def,
    Nat.add_sub_assoc (by decide : 1 ≤ 2), show (2 : ℕ) - 1 = 1 by decide]

private theorem remainder_eq_unitFraction_iff {a b x y r : ℕ}
    (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) (h : b + r = a * x) :
    (a : ℚ) / (b : ℚ) - 1 / (x : ℚ) = 1 / (y : ℚ) ↔ r * y = b * x := by
  have hbq : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hxq : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
  have hyq : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
  have hq : (b : ℚ) + r = (a : ℚ) * x := by exact_mod_cast h
  have hrq : (a : ℚ) * x - b = r := by linarith only [hq]
  simp only [div_sub_div _ _ hbq hxq, one_mul, mul_one, hrq,
    div_eq_div_iff (mul_ne_zero hbq hxq) hyq]
  norm_cast

/-- **Corollary 5**: a positive fraction `a / b` in reduced form has a two-term odd
greedy expansion if and only if `a` is even and
`b = a (∏_{p ∣ r} p^{⌈v_p(r)/2⌉}) (1 + 2t) - r` for a positive integer `r < 2a`
coprime to `2a` and a nonnegative integer `t`.

"Two terms" is as in Theorem 3; `⌈v_p(r)/2⌉` is written `(v_p(r) + 1) / 2` in `ℕ`.
Positivity of `a` and `b` is not assumed: both sides fail when `a = 0` or `b = 0`.

Source: Joel Louwsma and Joseph Martino, *Rational Numbers with Two-Term Odd Greedy
Expansion*, INTEGERS 25 (2025), Article A46, Corollary 5 (`integers-2025-A46-cor-5`). -/
public theorem twoTermOddGreedy_reduced_iff (a b : ℕ) (hab : Nat.Coprime a b) :
    (∃ x₁ x₂ : ℕ, MetaMathlibExt.IsOddGreedyChoice ((a : ℚ) / (b : ℚ)) x₁ ∧
        MetaMathlibExt.IsOddGreedyChoice ((a : ℚ) / (b : ℚ) - 1 / (x₁ : ℚ)) x₂ ∧
          (a : ℚ) / (b : ℚ) - 1 / (x₁ : ℚ) - 1 / (x₂ : ℚ) = 0) ↔
      Even a ∧ ∃ r t : ℕ, 0 < r ∧ r < 2 * a ∧ Nat.Coprime r (2 * a) ∧
        (b : ℤ) = ((a * (∏ p ∈ r.primeFactors, p ^ ((padicValNat p r + 1) / 2)) *
          (1 + 2 * t) : ℕ) : ℤ) - (r : ℤ) := by
  have hdvd {x r : ℕ} (h : b + r = a * x) : r ∣ b * x ↔ r ∣ a * x ^ 2 := by
    rw [pow_two, ← Nat.mul_assoc, ← h, Nat.add_mul]
    exact Nat.dvd_add_iff_left (Nat.dvd_mul_right r x)
  constructor
  · rintro ⟨x₁, x₂, h₁, h₂, hsum⟩
    have hpos := h₁.pos_r
    have ha : 0 < a := by
      by_contra! h
      have : a = 0 := by omega
      simp [this] at hpos
    have hb : 0 < b := by
      by_contra! h
      have : b = 0 := by omega
      simp [this] at hpos
    have haEven : Even a := by
      have hparity := even_num_of_even_sum_unit_fractions 2 even_two ![x₁, x₂]
        (by simp [Fin.forall_fin_two, h₁.odd, h₂.odd]) (a : ℤ) (b : ℤ)
        (by exact_mod_cast hb.ne') (by
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_natCast]
          linarith only [hsum])
      exact_mod_cast hparity
    have hbounds := (isOddGreedyChoice_iff a b x₁ ha hb h₁.odd).mp h₁
    let r := a * x₁ - b
    have hbr : b + r = a * x₁ := by dsimp [r]; omega
    have hcross := (remainder_eq_unitFraction_iff hb h₁.pos_d h₂.pos_d hbr).mp (sub_eq_zero.mp hsum)
    have hr : 0 < r := Nat.pos_of_mul_pos_right (hcross ▸ Nat.mul_pos hb h₁.pos_d)
    have hrcop : Nat.Coprime r a := by
      apply Nat.Coprime.symm
      simpa only [Nat.Coprime, r, Nat.gcd_mul_left_sub_right hbounds.1] using hab
    have hrcop₂ := (hrcop.of_dvd_right (even_iff_two_dvd.mp haEven)).mul_right hrcop
    have hsquare : r ∣ x₁ ^ 2 :=
      hrcop.dvd_mul_left.mp ((hdvd hbr).mp ⟨x₂, hcross.symm⟩)
    obtain ⟨u, hu⟩ := (Nat.dvd_pow_iff_ceilRoot_dvd (by decide : 2 ≠ 0)).mp hsquare
    obtain ⟨t, ht⟩ := (Nat.odd_mul.mp (hu ▸ h₁.odd)).2
    have hx : x₁ = Nat.ceilRoot 2 r * (1 + 2 * t) := by
      rw [hu, show u = 1 + 2 * t by omega]
    refine ⟨haEven, r, t, hr, by omega, hrcop₂, ?_⟩
    rw [← ceilRoot_two_eq_prod hr, eq_sub_iff_add_eq]
    have : b + r = a * Nat.ceilRoot 2 r * (1 + 2 * t) := by
      simpa only [hx, mul_assoc] using hbr
    exact_mod_cast this
  · rintro ⟨haEven, r, t, hr, hrBound, hrcop, hformula⟩
    have ha : 0 < a := by omega
    have hbOdd : Odd b := (hab.of_dvd_left (even_iff_two_dvd.mp haEven)).odd_of_left
    rw [← ceilRoot_two_eq_prod hr, eq_sub_iff_add_eq] at hformula
    let x := Nat.ceilRoot 2 r * (1 + 2 * t)
    have hbr : b + r = a * x := by
      rw [show a * x = a * Nat.ceilRoot 2 r * (1 + 2 * t) by exact (mul_assoc _ _ _).symm]
      exact_mod_cast hformula
    have hm : Nat.ceilRoot 2 r ∣ r :=
      (Nat.dvd_pow_iff_ceilRoot_dvd (by decide : 2 ≠ 0)).mp (by simp [pow_two])
    have hmOdd : Odd (Nat.ceilRoot 2 r) :=
      ((hrcop.of_dvd_left hm).of_dvd_right (Nat.dvd_mul_right 2 a)).odd_of_right
    have hxOdd : Odd x := hmOdd.mul ⟨t, by omega⟩
    have h₁ := (isOddGreedyChoice_iff a b x ha hbOdd.pos hxOdd).mpr ⟨by omega, by omega⟩
    have hsquare : r ∣ x ^ 2 :=
      (Nat.dvd_pow_iff_ceilRoot_dvd (by decide : 2 ≠ 0)).mpr (Nat.dvd_mul_right _ _)
    obtain ⟨y, hy⟩ := (hdvd hbr).mpr (dvd_mul_of_dvd_right hsquare a)
    have hyOdd : Odd y := (Nat.odd_mul.mp (hy ▸ hbOdd.mul hxOdd)).2
    have hrem := (remainder_eq_unitFraction_iff hbOdd.pos hxOdd.pos hyOdd.pos hbr).mpr hy.symm
    refine ⟨x, y, h₁, ?_, sub_eq_zero.mpr hrem⟩
    rw [hrem]
    exact (isOddGreedyChoice_iff 1 y y Nat.one_pos hyOdd.pos hyOdd).mpr (by simp)

end MathlibExt.NumberTheory.OddGreedyExpansionWanted
