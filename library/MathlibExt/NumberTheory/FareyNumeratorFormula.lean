/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination

/-!
# The number of Farey fractions with a given numerator

The definition `fareyNumeratorCount` counts the possible denominators, and
`fareyNumeratorCount_formula` evaluates the count for `0 < h < n` using Euler's totient and the
Möbius function. For `0 < h < n`, `0 < k` and `k * h < n`,
`fareyNumeratorCountBelow_inv_formula` evaluates the count strictly below `1/k`.

## References

* Rogelio Tomás García, *Farey Fractions with Equal Numerators and the Rank of Unit Fractions*,
  INTEGERS 24 (2024), Article A63, pp. 1–9, Section 2, Theorem 1 and Corollary 5 (p. 6).
  The proof of Corollary 5 uses the direct Möbius count from the proof of Theorem 1.
-/

namespace MathlibExt.NumberTheory.FareyNumeratorWanted

open Finset ArithmeticFunction

/-- **Number of Farey fractions with a given numerator.** For natural numbers $n$ and $h$, $N_n(h)$
is the number of integers $b$ with $h \le b \le n$ and $\gcd(h, b) = 1$; for $h \ge 1$ this is
the number of fractions with numerator $h$ in the Farey sequence of order $n$. -/
@[expose] public def fareyNumeratorCount (n h : ℕ) : ℕ :=
  ((Finset.Icc h n).filter (fun b => Nat.Coprime h b)).card

private theorem card_coprime_Ioc_eq_sum (h n : ℕ) (hh : 0 < h) :
    (((Ioc 0 n).filter h.Coprime).card : ℚ) =
      ∑ d ∈ h.divisors, (moebius d : ℚ) * (n / d : ℕ) := by
  have indicator (b : ℕ) :
      (if h.Coprime b then 1 else 0 : ℚ) =
        ∑ d ∈ h.divisors, if d ∣ b then (moebius d : ℚ) else 0 := by
    rw [← sum_filter]
    have hfilter : h.divisors.filter (fun d => d ∣ b) = (h.gcd b).divisors := by
      rw [← Nat.divisors_filter_dvd_of_dvd hh.ne' (Nat.gcd_dvd_left h b)]
      ext d
      simp +contextual [Nat.dvd_gcd_iff, Nat.dvd_of_mem_divisors]
    rw [hfilter]
    have hsum := congrArg (fun f : ArithmeticFunction ℚ => f (h.gcd b))
      (coe_moebius_mul_coe_zeta (R := ℚ))
    simpa only [coe_mul_zeta_apply, intCoe_apply, ArithmeticFunction.one_apply, Nat.Coprime]
      using hsum.symm
  rw [natCast_card_filter]
  simp_rw [indicator]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div, mul_comm]

private theorem sum_moebius_div_eq (h n : ℕ) :
    (∑ d ∈ h.divisors, (moebius d : ℚ) * (n / d : ℕ)) =
      (∑ d ∈ h.divisors, (moebius d : ℚ) / d) * n -
        ∑ d ∈ h.divisors, (moebius d : ℚ) * ((n % d : ℚ) / d) := by
  rw [sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  have hdecomp : (n % d : ℚ) + (d : ℚ) * (n / d : ℕ) = n := by
    exact_mod_cast Nat.mod_add_div n d
  have hquot : ((n / d : ℕ) : ℚ) = ((n : ℚ) - (n % d : ℚ)) / d := by
    apply (eq_div_iff hdq).2
    linear_combination hdecomp
  rw [hquot]
  ring

/-- **Coprime count above a multiple.** For `0 < h` and `k * h ≤ n`, the number of integers
`b` coprime to `h` with `k * h < b ≤ n` equals
`n * φ(h) / h - k * φ(h) - ∑_{d ∣ h} μ(d) * ((n mod d) / d)`, where `φ` is Euler's totient
function and `μ` the Möbius function; the term `k * φ(h)` counts the first `k` complete
blocks. -/
public theorem card_coprime_Ioc_mul_lower (h n k : ℕ) (hh : 0 < h) (hkn : k * h ≤ n) :
    (((Ioc (k * h) n).filter h.Coprime).card : ℚ) =
      (n : ℚ) * Nat.totient h / h - (k : ℚ) * Nat.totient h -
        ∑ d ∈ h.divisors, (moebius d : ℚ) * ((n % d : ℚ) / d) := by
  have hhq : (h : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
  have hone : Ioc 0 h = Ico 1 (1 + h) := by
    ext b
    simp only [mem_Ioc, mem_Ico]
    omega
  have htotient : ((Ioc 0 h).filter h.Coprime).card = h.totient := by
    rw [hone, Nat.filter_coprime_Ico_eq_totient]
  have hrem (m : ℕ) (hm : h ∣ m) :
      (∑ d ∈ h.divisors, (moebius d : ℚ) * ((m % d : ℚ) / d)) = 0 := by
    apply sum_eq_zero
    intro d hd
    simp [Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mem_divisors hd).trans hm)]
  have hcoef := card_coprime_Ioc_eq_sum h h hh
  rw [htotient, sum_moebius_div_eq, hrem h dvd_rfl, sub_zero] at hcoef
  have hcoef' : (∑ d ∈ h.divisors, (moebius d : ℚ) / d) = (h.totient : ℚ) / h :=
    (eq_div_iff hhq).2 hcoef.symm
  -- The count through k * h has zero remainder for every divisor of h.
  have hprefix : (((Ioc 0 (k * h)).filter h.Coprime).card : ℚ) = (k : ℚ) * h.totient := by
    rw [card_coprime_Ioc_eq_sum h _ hh, sum_moebius_div_eq, hcoef',
      hrem _ (dvd_mul_left h k), sub_zero, Nat.cast_mul, mul_left_comm, div_mul_cancel₀ _ hhq]
  have hdisj := disjoint_filter_filter (p := h.Coprime) (q := h.Coprime)
    (Ioc_disjoint_Ioc_of_le (a := 0) (d := n) (le_refl (k * h)))
  have htotal : (((Ioc 0 n).filter h.Coprime).card : ℚ) =
      (((Ioc 0 (k * h)).filter h.Coprime).card : ℚ) + ((Ioc (k * h) n).filter h.Coprime).card := by
    rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le (k * h)) hkn, filter_union,
      card_union_of_disjoint hdisj, Nat.cast_add]
  rw [card_coprime_Ioc_eq_sum h n hh, sum_moebius_div_eq, hcoef', hprefix] at htotal
  linear_combination -htotal

/-- **Formula for the number of Farey fractions with a given numerator.** Let $h$ and $n$ be
natural numbers with $0 < h < n$, and let $N_n(h)$ be the number of integers $b$ with
$h \le b \le n$ and $\gcd(h, b) = 1$ (the number of fractions with numerator $h$ in the Farey
sequence of order $n$). Then
$$
N_n(h) = \frac{n \varphi(h)}{h} - \sum_{d \mid h} \mu(d) \frac{n \bmod d}{d} -
\varphi(h) + \delta_{1h},
$$
where $\varphi$ is Euler's totient function, $\mu$ is the Möbius function, the sum runs over the
positive divisors $d$ of $h$, $(n \bmod d)/d$ is the fractional part of $n/d$, and $\delta_{1h}$ is
$1$ if $h = 1$ and $0$ otherwise.

Source: Rogelio Tomás García, "Farey Fractions with
Equal Numerators and the Rank of Unit Fractions",
Theorem 1. -/
public theorem fareyNumeratorCount_formula (h n : ℕ)
    (hh : 0 < h) (hhn : h < n) :
    (fareyNumeratorCount n h : ℚ) =
      (Nat.totient h : ℚ) * (n : ℚ) / h -
        ∑ d ∈ h.divisors,
          (ArithmeticFunction.moebius d : ℚ) *
            ((n % d : ℚ) / d) -
        (Nat.totient h : ℚ) + (if h = 1 then 1 else 0) := by
  have hmiddle := card_coprime_Ioc_mul_lower h n 1 hh (by simpa only [one_mul] using hhn.le)
  simp only [one_mul, Nat.cast_one] at hmiddle
  -- The endpoint h contributes exactly when h = 1.
  have hend : (fareyNumeratorCount n h : ℚ) =
      (((Ioc h n).filter h.Coprime).card : ℚ) + (if h = 1 then 1 else 0) := by
    rw [fareyNumeratorCount, ← insert_left_Ioc hhn.le, filter_insert]
    simp only [show h.Coprime h ↔ h = 1 by simp [Nat.Coprime]]
    split_ifs <;> simp [card_insert_of_notMem, mem_filter, mem_Ioc]
  rw [hend, hmiddle]
  ring

/-- Counts denominators `h ≤ b ≤ n` coprime to `h` with `h / b < x`.
For a positive numerator `h`, this is the paper's `N_n^x(h)`: the number of
Farey fractions of order `n` with numerator `h` and value strictly below `x`.
For `h = 0`, the count is one if `1 ≤ n` and `0 < x`, and zero otherwise;
for example, at order `1` and cutoff `1/2` it counts `0/1`.

Source: Rogelio Tomás García, "Farey Fractions with
Equal Numerators and the Rank of Unit Fractions",
INTEGERS 24 (2024), Article A63, Section 1. -/
@[expose] public def fareyNumeratorCountBelow (n h : ℕ) (x : ℚ) : ℕ :=
  ((Finset.Icc h n).filter (fun b =>
    Nat.Coprime h b ∧ (h : ℚ) / b < x)).card

/-- In `F_5` the fractions with numerator `1` below
`1/2` are `1/5, 1/4, 1/3`, so `N_5^{1/2}(1) = 3`.

Source: Rogelio Tomás García, "Farey Fractions with
Equal Numerators and the Rank of Unit Fractions",
INTEGERS 24 (2024), Article A63, Section 1. -/
public theorem fareyNumeratorCountBelow_five_one_half :
    fareyNumeratorCountBelow 5 1 (1 / 2) = 3 := by
  decide +kernel

/-- Restricting to values below `x` can only lower
the count: `N_n^x(h) ≤ N_n(h)`.

Source: Rogelio Tomás García, "Farey Fractions with
Equal Numerators and the Rank of Unit Fractions",
INTEGERS 24 (2024), Article A63, Section 1. -/
public theorem fareyNumeratorCountBelow_le (n h : ℕ) (x : ℚ) :
    fareyNumeratorCountBelow n h x ≤
      fareyNumeratorCount n h := by
  unfold fareyNumeratorCountBelow fareyNumeratorCount
  exact Finset.card_le_card (fun b hb => by
    simp only [Finset.mem_filter] at hb ⊢
    exact ⟨hb.1, hb.2.1⟩)

/-- **Corollary 5**: for `0 < h < n`, `0 < k`, and `k * h < n`,
`N_n^{1/k}(h) = n φ(h)/h - k φ(h) - ∑_{d ∣ h} μ(d) {n/d}`.

Source: Rogelio Tomás García, "Farey Fractions with
Equal Numerators and the Rank of Unit Fractions",
INTEGERS 24 (2024), Article A63, Corollary 5. -/
public theorem fareyNumeratorCountBelow_inv_formula (h n k : ℕ)
    (hh : 0 < h) (hhn : h < n) (hk : 0 < k) (hkn : k * h < n) :
    (fareyNumeratorCountBelow n h (1 / (k : ℚ)) : ℚ) =
      (n : ℚ) * Nat.totient h / h - (k : ℚ) * Nat.totient h -
        ∑ d ∈ h.divisors,
          (ArithmeticFunction.moebius d : ℚ) * (((n % d : ℕ) : ℚ) / d) := by
  have hcut : h ≤ k * h := by
    simpa only [one_mul] using Nat.mul_le_mul_right h (show 1 ≤ k from hk)
  have hdiv (b : ℕ) (hb : 0 < b) : (h : ℚ) / b < 1 / (k : ℚ) ↔ k * h < b := by
    have hbq : (0 : ℚ) < b := by exact_mod_cast hb
    have hkq : (0 : ℚ) < k := by exact_mod_cast hk
    rw [div_lt_div_iff₀ hbq hkq, one_mul, mul_comm (h : ℚ)]
    norm_cast
  -- The endpoint h itself cannot lie strictly below 1/k.
  have hstart : ¬(h.Coprime h ∧ (h : ℚ) / h < 1 / (k : ℚ)) :=
    fun hb => (not_lt_of_ge hcut) ((hdiv h hh).mp hb.2)
  rw [fareyNumeratorCountBelow, ← insert_left_Ioc hhn.le, filter_insert, ite_eq_right hstart]
  have hfilter : ((Ioc h n).filter fun b => h.Coprime b ∧ (h : ℚ) / b < 1 / (k : ℚ)) =
      (Ioc (k * h) n).filter h.Coprime := by
    ext b
    simp only [mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨hhb, hbn⟩, hcop, hlt⟩
      exact ⟨⟨(hdiv b (hh.trans hhb)).mp hlt, hbn⟩, hcop⟩
    · rintro ⟨⟨hkb, hbn⟩, hcop⟩
      have hhb := hcut.trans_lt hkb
      exact ⟨⟨hhb, hbn⟩, hcop, (hdiv b (hh.trans hhb)).mpr hkb⟩
  rw [hfilter]
  exact card_coprime_Ioc_mul_lower h n k hh hkn.le

end MathlibExt.NumberTheory.FareyNumeratorWanted
