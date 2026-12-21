/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import MathlibExt.NumberTheory.PowAddPowEqSq
public import MathlibExt.NumberTheory.PowAddPowEqSqEvenExponent
public import MathlibExt.NumberTheory.PowAddPowEqSqModFourOne
public import MathlibExt.NumberTheory.PowAddPowEqSqModSixty
public import MathlibExt.NumberTheory.PowAddPowEqSqOppositeParity
public import MathlibExt.NumberTheory.PowAddPowEqSqTwoPow
public import MathlibExt.NumberTheory.ThreePowAddThirtyfivePow
public import MathlibExt.NumberTheory.TwoPowAddFifteenPow
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.GeneralizedFermatExponents

/-!
# Perfect powers one less than a square

`pow_add_one_eq_sq` classifies the solutions of `n ^ x + 1 = z ^ 2` for positive bases
other than two.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.PowAddPowEqSqWanted

section Helpers

private lemma pow_diff (a b : ℤ) (k : ℕ) :
    ∃ d : ℤ, a ^ (k + 1) - b ^ (k + 1) =
      (a - b) * ((k + 1 : ℤ) * a ^ k + (a - b) * d) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨d, hd⟩ := ih
    refine ⟨b * d - (k + 1 : ℤ) * a ^ k, ?_⟩
    push_cast
    linear_combination b * hd

-- The two applications of this factorization follow P. Leonetti, On consecutive
-- perfect powers with elementary methods, arXiv:1305.0892, §3.2, Lemma 3.
private lemma square_diff {p : ℕ} (hp : p.Prime) {a b c : ℤ} (hab : b < a)
    (h : a ^ p - b ^ p = c ^ 2) (hc : ¬ (p : ℤ) ∣ c)
    (ha : ∀ r : ℕ, r.Prime → (r : ℤ) ∣ a → (r : ℤ) ∣ c → False) :
    ∃ t : ℕ, a - b = (t : ℤ) ^ 2 := by
  obtain _ | k := p
  · exact absurd rfl hp.ne_zero
  obtain ⟨d, hd⟩ := pow_diff a b k
  let q := (k + 1 : ℤ) * a ^ k + (a - b) * d
  have hf : (a - b).natAbs * q.natAbs = c.natAbs ^ 2 := by
    rw [← Int.natAbs_mul, ← Int.natAbs_pow, ← h, hd]
  have hg : (a - b).natAbs.Coprime q.natAbs := by
    refine Nat.coprime_of_dvd fun r hr hu hv => ?_
    have hrc : r ∣ c.natAbs := hr.dvd_of_dvd_pow (hf ▸ dvd_mul_of_dvd_left hu _)
    have hu' : (r : ℤ) ∣ a - b := Int.natAbs_dvd_natAbs.mp (by simpa using hu)
    have hv' : (r : ℤ) ∣ q := Int.natAbs_dvd_natAbs.mp (by simpa using hv)
    have hw := dvd_sub hv' (dvd_mul_of_dvd_left hu' d)
    simp only [q, add_sub_cancel_right] at hw
    have hj := Int.natAbs_dvd_natAbs.mpr hw
    rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_pow,
      ← Nat.cast_add_one, Int.natAbs_natCast] at hj
    have hrc' : (r : ℤ) ∣ c := Int.natAbs_dvd_natAbs.mp (by simpa using hrc)
    rcases hr.dvd_mul.mp hj with he | he
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr hp).mp he
      exact hc hrc'
    · exact ha r hr (Int.natAbs_dvd_natAbs.mp (by simpa using hr.dvd_of_dvd_pow he)) hrc'
  obtain ⟨t, ht⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hg.gcd_eq_one) hf
  refine ⟨t, ?_⟩
  rw [← Nat.cast_pow, ← ht, Int.natAbs_of_nonneg (by omega)]

-- Descend by multiplication by t - √n, tracking divisibility on alternate steps.
private lemma pell_step {n t : ℕ} (hn : Even n) (ht : n + 1 = t ^ 2) (ht' : 1 < t)
    (v u : ℕ) (h : n * v ^ 2 + 1 = u ^ 2) :
    (Even v → t ∣ v) ∧ (Odd v → t ∣ u) := by
  induction v using Nat.strong_induction_on generalizing u with
  | ind v ih =>
    by_cases hv : v = 0
    · simp [hv]
    have hu : Odd u := by
      have ho : Odd (u ^ 2) := h ▸ (hn.mul_right _).add_one
      exact (Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp ho
    have htodd : Odd t := (Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp (ht ▸ hn.add_one)
    have h₁ : u ≤ t * v := by
      apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      rw [mul_pow, ← ht]
      nlinarith [show 0 < v ^ 2 from pow_pos (Nat.pos_of_ne_zero hv) _]
    have h₂ : t * v < u + v := by
      have hl : v ≤ u := by nlinarith [Nat.mul_le_mul_right (v ^ 2) (show 1 ≤ n by nlinarith)]
      nlinarith [Nat.mul_le_mul_right v hl, congrArg (· * v ^ 2) ht]
    have h₃ : n * v ≤ t * u := by
      apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      rw [mul_pow, mul_pow, ← ht, ← h]
      nlinarith
    obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le h₁
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le h₃
    have he : n * w ^ 2 + 1 = s ^ 2 := by
      zify at hw hs ht h ⊢
      rw [show (w : ℤ) = (t : ℤ) * v - u by omega, show (s : ℤ) = (t : ℤ) * u - n * v by omega]
      linear_combination -((n : ℤ) * v ^ 2 - u ^ 2) * ht + h
    have hi := ih w (by omega) s he
    have hpar := Nat.odd_iff.mp hu
    constructor
    · intro hv'
      have hw' := Nat.even_iff.mp (hv'.mul_left t)
      have hd := hi.2 (Nat.odd_iff.mpr (by omega))
      have hvd : t ∣ n * v := (Nat.dvd_add_left hd).mp (by rw [← hs]; simp)
      have hcop : t.Coprime n := by
        apply Nat.Coprime.of_dvd_left (dvd_pow_self t (by decide : 2 ≠ 0))
        rw [← ht, Nat.coprime_self_add_left]
        simp
      exact hcop.dvd_of_dvd_mul_left hvd
    · intro hv'
      have hw' := Nat.odd_iff.mp (htodd.mul hv')
      have hd := hi.1 (Nat.even_iff.mpr (by omega))
      exact (Nat.dvd_add_left hd).mp (by rw [← hw]; simp)

private lemma prime_dvd_root {n p z : ℕ} (hp : p.Prime) (ho : Odd p)
    (hn : Even n) (hn' : 0 < n) (h : n ^ p + 1 = z ^ 2) : p ∣ z := by
  by_contra hd
  have he : (1 : ℤ) ^ p - (-(n : ℤ)) ^ p = (z : ℤ) ^ 2 := by
    rw [one_pow, ho.neg_pow, sub_neg_eq_add, add_comm]
    exact_mod_cast h
  obtain ⟨t, ht⟩ := square_diff hp (by omega) he (by exact_mod_cast hd)
    (fun r hr hr1 _ => hr.not_dvd_one (by exact_mod_cast hr1))
  rw [sub_neg_eq_add, add_comm] at ht
  have ht' : n + 1 = t ^ 2 := by exact_mod_cast ht
  have ht1 : 1 < t := by nlinarith
  obtain ⟨k, hk⟩ := ho
  have hk' : k ≠ 0 := by have := hp.two_le; omega
  rw [hk, pow_succ', mul_comm 2 k, pow_mul] at h
  have hdv := (pell_step hn ht' ht1 (n ^ k) z h).1 (hn.pow_of_ne_zero hk')
  have hc : t.Coprime n := by
    apply Nat.Coprime.of_dvd_left (dvd_pow_self t (by decide : 2 ≠ 0))
    rw [← ht', Nat.coprime_self_add_left]
    simp
  exact ht1.ne' ((hc.pow_right k).eq_one_of_dvd hdv)

-- Of the consecutive integers (z ± 1)/2, the odd one is a p-th power.
private lemma no_pair {p z m l n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (ho : Odd p)
    (hz : p ∣ z) (hm : Odd m) (hl : 0 < l) (hs : z = m + l)
    (hg : m = l + 1 ∨ l = m + 1) (hf : m * (4 * l) = n ^ p) : False := by
  have hc : m.Coprime l := by
    rcases hg with e | e
    · rw [e, Nat.coprime_self_add_left]; simp
    · rw [e, Nat.coprime_self_add_right]; simp
  have hc' : m.Coprime (4 * l) := (hm.coprime_two_right.pow_right 2).mul_right hc
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc'.gcd_eq_one) hf
  obtain ⟨B, hB⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc'.symm.gcd_eq_one)
    (by rwa [mul_comm (4 * l) m])
  have hm0 : 0 < m := by have := Nat.odd_iff.mp hm; omega
  have hB0 : B ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne_zero] at hB
    omega
  have hBe : 2 ∣ B := Nat.prime_two.dvd_of_dvd_pow (n := p) (by omega)
  have hlt : B < 2 * a := by
    by_contra! hle
    have hpow := Nat.pow_le_pow_left hle p
    rw [mul_pow, ← ha, ← hB] at hpow
    have h32 := Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by decide : 0 < 2) hp5)
    norm_num at h32
    omega
  have ha1 : 1 < a := by omega
  obtain ⟨b, c, hb, he, hd, hc2⟩ :
      ∃ b c : ℤ, b.natAbs = B ∧ ((a : ℤ) ^ 2) ^ p - b ^ p = c ^ 2 ∧
        (2 * c = z - 3 ∨ 2 * c = z + 3) ∧ (c = m - 2 ∨ c = m + 2) := by
    have hA : ((a : ℤ) ^ 2) ^ p = (m : ℤ) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul, ← Nat.cast_pow, ← ha]
    have hB' : (B : ℤ) ^ p = 4 * l := by exact_mod_cast hB.symm
    rcases hg with e | e
    · refine ⟨B, m - 2, by simp, ?_, by omega, by omega⟩
      rw [hA, hB']
      zify at e
      nlinarith
    · refine ⟨- (B : ℤ), m + 2, by simp, ?_, by omega, by omega⟩
      rw [hA, ho.neg_pow, hB']
      zify at e
      nlinarith
  have hpc : ¬ (p : ℤ) ∣ c := by
    intro h
    have hd' : (p : ℤ) ∣ z := by exact_mod_cast hz
    have hd2 := dvd_mul_of_dvd_right h (2 : ℤ)
    have h3 : (p : ℤ) ∣ 3 := by
      rcases hd with e | e
      · convert dvd_sub hd' hd2 using 1; omega
      · convert dvd_sub hd2 hd' using 1; omega
    have h3' : p ∣ 3 := by exact_mod_cast h3
    have := Nat.le_of_dvd (by decide : 0 < 3) h3'
    omega
  have hlo : ((a : ℤ) - 1) ^ 2 < (a : ℤ) ^ 2 - b := by
    nlinarith [show b ≤ 2 * (a : ℤ) - 2 by omega]
  have hhi : (a : ℤ) ^ 2 - b < ((a : ℤ) + 1) ^ 2 := by
    nlinarith [show -b < 2 * (a : ℤ) by omega]
  obtain ⟨t, ht⟩ := square_diff hp (by nlinarith) he hpc (by
    intro r hr hra hrc
    have hr' : r ∣ a ^ 2 := by exact_mod_cast hra
    have hrm : r ∣ m := ha ▸ dvd_pow (hr.dvd_of_dvd_pow hr') hp.ne_zero
    have hrm' : (r : ℤ) ∣ m := by exact_mod_cast hrm
    have hr2 : (r : ℤ) ∣ 2 := by
      rcases hc2 with e | e
      · convert dvd_sub hrm' hrc using 1; omega
      · convert dvd_sub hrc hrm' using 1; omega
    have hr2' : r ∣ 2 := by exact_mod_cast hr2
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr2'
    have := Nat.odd_iff.mp hm
    omega)
  have hta : t = a := by
    rcases lt_trichotomy t a with h | h | h
    · nlinarith [show (t : ℤ) ≤ a - 1 by omega]
    · exact h
    · nlinarith [show (a : ℤ) + 1 ≤ t by omega]
  subst t
  have : b = 0 := by omega
  simp [this] at hb
  omega

private lemma no_large_prime {n p z : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hn : 0 < n) (h : n ^ p + 1 = z ^ 2) : False := by
  have ho := hp.odd_of_ne_two (by omega)
  have hn' := pow_pos hn p
  rcases Nat.even_or_odd n with he | he
  · have hd := prime_dvd_root hp ho he hn h
    have hz : Odd z := (Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp
      (h ▸ (he.pow_of_ne_zero hp.ne_zero).add_one)
    obtain ⟨k, rfl⟩ := hz
    have hk : 0 < k := by nlinarith
    rcases Nat.even_or_odd k with hk' | hk'
    · exact no_pair (m := k + 1) (l := k) (n := n) hp hp5 ho hd hk'.add_one hk
        (by omega) (.inl rfl) (by nlinarith)
    · exact no_pair (m := k) (l := k + 1) (n := n) hp hp5 ho hd hk' (by omega)
        (by omega) (.inr rfl) (by nlinarith)
  · obtain _ | k := z
    · simp at h
    have hf : k * (k + 2) = n ^ p := by nlinarith
    obtain ⟨hk, hk2⟩ := Nat.odd_mul.mp (hf ▸ he.pow)
    have hc : k.Coprime (k + 2) := Nat.coprime_self_add_right.mpr hk.coprime_two_right
    obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.gcd_eq_one) hf
    obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.symm.gcd_eq_one)
      (by rwa [mul_comm (k + 2) k])
    have hab : a < b := (Nat.pow_lt_pow_iff_left hp.ne_zero).mp (by omega)
    have ha' := Nat.odd_iff.mp ((Nat.odd_pow_iff hp.ne_zero).mp (ha ▸ hk))
    have hb' := Nat.odd_iff.mp ((Nat.odd_pow_iff hp.ne_zero).mp (hb ▸ hk2))
    have hl := (pow_add_pow_le (Nat.zero_le a) (Nat.zero_le 2) hp.ne_zero).trans
      (Nat.pow_le_pow_left (show a + 2 ≤ b by omega) p)
    have h32 := Nat.pow_le_pow_right (by decide : 0 < 2) hp5
    omega

private lemma prime_case {n p z : ℕ} (hp : p.Prime) (hn : 0 < n) (hn2 : n ≠ 2)
    (h : n ^ p + 1 = z ^ 2) : False := by
  rcases hp.eq_two_or_odd with rfl | ho
  · have : n < z := by nlinarith
    nlinarith
  by_cases hp3 : p = 3
  · subst p
    have hz : z ≠ 0 := by rintro rfl; simp at h
    have ht := MetaMathlibExt.eq_two_of_sq_eq_cube_add_one (x := (n : ℚ)) (y := (z : ℚ))
      (by exact_mod_cast hn.ne') (by exact_mod_cast hz) (by exact_mod_cast h.symm)
    exact hn2 (by exact_mod_cast ht)
  have := hp.two_le
  exact no_large_prime hp (by omega) hn h

end Helpers

/-- **Solutions of $n^x + 1 = z^2$ for $n \ne 2$.** Let $n \ge 1$ be a natural number with
$n \ne 2$. For natural numbers $x$ and $z$, $n^x + 1 = z^2$ holds if and only if $x = 1$ and
$z^2 = n + 1$.

Source: Suton Tadee, "On the Diophantine Equation
`n^x + (5p)^y = z^2`", Lemma 1. -/
public theorem pow_add_one_eq_sq (n x z : ℕ) (hn : 1 ≤ n)
    (hn2 : n ≠ 2) :
    n ^ x + 1 = z ^ 2 ↔ x = 1 ∧ z ^ 2 = n + 1 := by
  constructor
  · intro h
    suffices hx : x = 1 from ⟨hx, by simpa [hx] using h.symm⟩
    by_contra hx
    obtain ⟨p, hp, k, rfl⟩ := Nat.exists_prime_and_dvd hx
    rw [mul_comm, pow_mul] at h
    refine prime_case hp (pow_pos hn k) ?_ h
    intro he
    exact hn2 (Nat.prime_two.pow_eq_iff.mp he).1
  · rintro ⟨rfl, hz⟩
    rw [pow_one, hz]

end MathlibExt.NumberTheory.PowAddPowEqSqWanted
