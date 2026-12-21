/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Bernoulli
import MathlibExt.NumberTheory.Bernoulli.KummerCongruence
import MathlibExt.NumberTheory.Bernoulli.SumModPrime
import Mathlib.Tactic.FieldSimp

/-!
# Adams' divisibility and Kummer's congruence for ordinary divided Bernoulli numbers

## References

* B. C. Kellner, [*On irregular prime power divisors of the Bernoulli numbers*](https://arxiv.org/abs/math/0409223v4),
  §1, (1.3) and (1.5), pp. 1–2.
* [NIST DLMF, §24.10](https://dlmf.nist.gov/24.10), (24.10.3) and (24.10.8).
-/

namespace MetaMathlibExt

private abbrev Q (k : ℕ) : ℚ := bernoulli k / k
private abbrev C (p k : ℕ) : ℚ := 1 - (p : ℚ)^(k - 1)
private abbrev beta (p k : ℕ) := C p k * Q k

private lemma congr_small {p m n : ℕ} [Fact p.Prime] (hm : ¬p - 1 ∣ m) (hn : ¬p - 1 ∣ n)
    (h : m ≡ n [MOD p - 1]) : padicNorm p (beta p m - beta p n) < 1 := by
  have hp : (1:ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rcases kummer_congruence (t := 0) hm hn (by simpa using h) with he|he
  · simp [beta,Q,C,← mul_div_assoc,he]
  · change padicNorm p (C p m * Q m - C p n * Q n) < 1
    dsimp [C,Q]; rw [← mul_div_assoc,← mul_div_assoc]
    by_cases hz : (1-(p:ℚ)^(m - 1))*bernoulli m/m - (1-(p:ℚ)^(n - 1))*bernoulli n/n = 0
    · rw [hz,padicNorm.zero]; decide
    · rw [padicNorm.eq_zpow_of_ne_zero hz]
      apply lt_of_lt_of_eq _ (zpow_zero (p:ℚ))
      apply (zpow_lt_zpow_iff_right₀ hp).mpr; omega

private lemma pow_small {p k : ℕ} [Fact p.Prime] (hk : 1 < k) :
    padicNorm p ((p : ℚ)^(k - 1)) < 1 := by
  have hd : p ∣ p^(k - 1) := dvd_pow_self _ (by omega)
  simpa only [Nat.cast_pow] using (padicNorm.nat_lt_one_iff (p^(k - 1))).mpr hd

private lemma corr_unit {p k : ℕ} [Fact p.Prime] (hk : 1 < k) : padicNorm p (C p k) = 1 := by
  rw [C,sub_eq_add_neg,padicNorm.add_eq_max_of_ne, padicNorm.one,padicNorm.neg,
    max_eq_left (pow_small hk).le]
  simpa only [padicNorm.one,padicNorm.neg] using (pow_small (p := p) hk).ne.symm

private lemma integral {p k : ℕ} [Fact p.Prime] (hk : 1 < k) (hkd : ¬p - 1 ∣ k) :
    padicNorm p (Q k) ≤ 1 := by
  have hp : p.Prime := Fact.out
  have hp₂ : p ≠ 2 := by rintro rfl; simp at hkd
  let r := k % (p - 1)
  have hgc : r ≡ k [MOD p - 1] := Nat.mod_modEq ..
  have hr : r < p - 1 := Nat.mod_lt _ (by have := hp.two_le; omega)
  have hr₀ : 0 < r := by dsimp [r]; by_contra! hz; exact hkd (Nat.dvd_of_mod_eq_zero (by omega))
  have hr' : ¬p - 1 ∣ r := fun h ↦ (Nat.le_of_dvd hr₀ h).not_gt hr
  obtain ⟨a,ha⟩ := hp.odd_of_ne_two hp₂
  have hB := padicValuation_bernoulli_le_one (j := r) ha (by omega) (by omega)
  have hden := Rat.padicValuation_le_one_iff.mp hB
  have hval : padicNorm p (bernoulli r) ≤ 1 := by
    nth_rw 1 [← (bernoulli r).num_div_den]
    rw [padicNorm.div,(padicNorm.nat_eq_one_iff _).mpr hden,div_one]; exact padicNorm.of_int _
  have hv : padicNorm p (beta p r) ≤ 1 := by
    have hC : padicNorm p (C p r) ≤ 1 := (padicNorm.sub.trans (max_le (by rw [padicNorm.one])
      (by simpa only [Nat.cast_pow] using padicNorm.of_nat (p := p) (p^(r-1)))))
    have hR : ¬p ∣ r := fun h ↦ (Nat.le_of_dvd hr₀ h).not_gt (by omega)
    dsimp [beta,Q]; rw [padicNorm.mul,padicNorm.div,(padicNorm.nat_eq_one_iff _).mpr hR,div_one]
    exact (mul_le_mul_of_nonneg_right hC (padicNorm.nonneg _)).trans (by simpa using hval)
  have hd := congr_small hkd hr' hgc.symm
  have hh : padicNorm p (beta p k) ≤ 1 := by
    rw [← sub_add_cancel (beta p k) (beta p r)]
    exact padicNorm.nonarchimedean.trans (max_le hd.le hv)
  simpa only [beta,padicNorm.mul,corr_unit hk,one_mul] using hh

/-- **Integrality of divided Bernoulli numbers away from the exceptional class.** For a prime
$p$ and an index $k>1$ not divisible by $p-1$, the rational number $B_k/k$ has $p$-adic norm
at most one.

Source: B. C. Kellner, [*On irregular prime power divisors of the Bernoulli numbers*](https://arxiv.org/abs/math/0409223v4),
§1, paragraph before (1.5), p. 2 (background). The norm bound here includes odd indices. -/
public theorem divided_bernoulli_padicNorm_le_one {p k : ℕ} [Fact p.Prime] (hk : 1 < k)
    (h : ¬p - 1 ∣ k) : padicNorm p (bernoulli k / k) ≤ 1 := integral hk h

/-- **Adams' divisibility theorem.** Let $k$ be a positive even integer and $p$ a prime
such that $p - 1$ does not divide $k$. For every $e\ge0$ with $p^e$ dividing $k$, the power
$p^e$ divides the reduced numerator of $B_k$.

Source: [NIST DLMF, §24.10(iv)](https://dlmf.nist.gov/24.10#E8), (24.10.8), for $e\ge1$; the
statement here also includes $e=0$. -/
public theorem adams_prime_pow_dvd_bernoulli_num {p k e : ℕ} (hp : p.Prime) (hk : 0 < k)
    (he : Even k) (hkd : ¬p - 1 ∣ k) (hd : p ^ e ∣ k) : ((p^e : ℕ) : ℤ) ∣ (bernoulli k).num := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hk₁ : 1 < k := by obtain ⟨t,ht⟩ := he; omega
  apply padicNorm.dvd_iff_norm_le.mpr
  have H := padicNorm.dvd_iff_norm_le (p := p) (z := (k:ℤ)) (n := e) |>.mp (by exact_mod_cast hd)
  rw [Int.cast_natCast] at H
  have hh : ((bernoulli k).num : ℚ) = Q k * k * (bernoulli k).den := by
    rw [Q,div_mul_cancel₀ _ (by positivity),Rat.mul_den_eq_num]
  rw [hh,padicNorm.mul,padicNorm.mul]
  calc
    _ ≤ (1 * padicNorm p (k:ℚ))*1 :=
      mul_le_mul (mul_le_mul_of_nonneg_right (integral hk₁ hkd) (padicNorm.nonneg _))
        (padicNorm.of_nat _) (padicNorm.nonneg _) (by simp [padicNorm.nonneg])
    _ ≤ _ := by simpa using H

/-- **Kummer's prime congruence without Euler factors.** Let $p$ be prime and let $B_j$ denote
the $j$-th Bernoulli number, with $B_1=-1/2$. If $m,n$ are positive even indices
congruent modulo $p - 1$ in a nonzero residue class, then $p$ divides the reduced numerator
of $B_m/m-B_n/n$. This includes indices divisible by $p$.

Source: [NIST DLMF, §24.10(ii)](https://dlmf.nist.gov/24.10#E3), (24.10.3). -/
public theorem kummer_dvd_divided_bernoulli_difference {p m n : ℕ} (hp : p.Prime)
    (hm : 0 < m) (hem : Even m) (hn : 0 < n) (hen : Even n)
    (hmd : ¬p - 1 ∣ m) (h : m ≡ n [MOD p - 1]) :
    (p : ℤ) ∣ (bernoulli m / m - bernoulli n / n).num := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hnd : ¬p - 1 ∣ n := fun hd ↦ hmd (Nat.modEq_zero_iff_dvd.mp (h.trans hd.modEq_zero_nat))
  have small {k : ℕ} (hk : 1 < k) (hd : ¬p - 1 ∣ k) : padicNorm p ((p:ℚ)^(k - 1)*Q k) < 1 := by
    rw [padicNorm.mul]
    exact (mul_le_mul_of_nonneg_left (integral hk hd) (padicNorm.nonneg _)).trans_lt
      (by simpa using pow_small (p := p) hk)
  have hm₁ : 1 < m := by obtain ⟨t,ht⟩ := hem; omega
  have hn₁ : 1 < n := by obtain ⟨t,ht⟩ := hen; omega
  let D := Q m - Q n
  have heq : D = (beta p m-beta p n) + ((p:ℚ)^(m - 1)*Q m-(p:ℚ)^(n - 1)*Q n) := by
    dsimp [D,beta,C]; ring
  have hd : padicNorm p D < 1 := by
    rw [heq]
    exact padicNorm.nonarchimedean.trans_lt (max_lt (congr_small hmd hnd h)
      (padicNorm.sub.trans_lt (max_lt (small hm₁ hmd) (small hn₁ hnd))))
  apply (padicNorm.int_lt_one_iff (p := p) D.num).mp
  rw [← D.mul_den_eq_num,padicNorm.mul]
  exact (mul_le_mul_of_nonneg_left (padicNorm.of_nat _) (padicNorm.nonneg _)).trans_lt
    (by simpa using hd)

end MetaMathlibExt
