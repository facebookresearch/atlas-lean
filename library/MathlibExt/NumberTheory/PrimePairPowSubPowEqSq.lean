/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.RingTheory.PrincipalIdealDomain
import MathlibExt.NumberTheory.GaussianIntPrimeBasics

/-!
# Square differences of prime-pair powers

For a zero second exponent we factor a sum of two squares over the Gaussian integers.
For positive exponents, elementary congruences and a factorization over the naturals suffice.
-/

namespace MetaMathlibExt
namespace prime_pair_pow_sub_pow_eq_sq_iff

-- A power of (1+2ai)² has real part 1+4ca²r and imaginary part 4caj. Keeping the
-- factor a² in the real part allows a to have arbitrary 2-adic valuation.
private def block (c a r j : ℤ) : GaussianInt := ⟨1 + 4 * c * a ^ 2 * r, 4 * c * a * j⟩

private lemma block_sq (c a r j : ℤ) :
    block c a r j ^ 2 =
      block (2 * c) a (r + 2 * c * (a ^ 2 * r ^ 2 - j ^ 2)) (j + 4 * c * a ^ 2 * r * j) := by
  ext <;> simp [block, sq, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

private lemma block_mul (c a r j s k : ℤ) :
    block c a r j * block c a s k =
      block c a (r + s + 4 * c * (a ^ 2 * r * s - j * k))
        (j + k + 4 * c * a ^ 2 * (r * k + s * j)) := by
  ext <;> simp [block, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

private lemma block_two_pow (a : ℤ) (s : ℕ) : ∃ r j : ℤ, Odd r ∧
    (block 1 a (-1) 1) ^ (2 ^ s) = block (2 ^ s) a r j := by
  induction s with
  | zero => exact ⟨-1, 1, by decide, by simp⟩
  | succ s ih =>
    obtain ⟨r, j, hr, he⟩ := ih
    rw [pow_succ 2 s, pow_mul, he, block_sq, pow_succ (2 : ℤ) s]
    rw [mul_comm ((2 : ℤ) ^ s) 2]
    refine ⟨_, _, ?_, rfl⟩
    rw [mul_assoc 2]; exact hr.add_even (even_two_mul _)

private lemma block_pow (c a r j : ℤ) (hr : Odd r) (t : ℕ) : ∃ u v : ℤ,
    u % 2 = (t : ℤ) % 2 ∧ (block c a r j) ^ t = block c a u v := by
  induction t with
  | zero => exact ⟨0, 0, rfl, by ext <;> simp [block]⟩
  | succ t ih =>
    obtain ⟨u, v, hu, he⟩ := ih
    rw [pow_succ, he, block_mul]
    refine ⟨_, _, ?_, rfl⟩
    obtain ⟨d, hd⟩ := hr
    rw [mul_assoc 4]
    push_cast
    omega

private theorem eq_zero_of_re_pow_eq_one_or_neg_one (a : ℤ) (ha : a ≠ 0) (k : ℕ)
    (h : ((⟨1, 2 * a⟩ : GaussianInt) ^ (2 * k + 1)).re = 1 ∨
      ((⟨1, 2 * a⟩ : GaussianInt) ^ (2 * k + 1)).re = -1) : k = 0 := by
  by_contra hk
  obtain ⟨s, t, ht, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hk
  let b : GaussianInt := ⟨1, 2 * a⟩
  have hs : b ^ 2 = block 1 a (-1) 1 := by
    ext <;> simp [b, block, sq, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring
  obtain ⟨r, j, hr, he⟩ := block_two_pow a s
  obtain ⟨u, v, hu, he'⟩ := block_pow (2 ^ s) a r j hr t
  have ht' : (t : ℤ) % 2 = 1 := by obtain ⟨i, rfl⟩ := ht; push_cast; omega
  rw [ht'] at hu
  have hbr : (b ^ (2 * (2 ^ s * t) + 1)).re = 1 + 4 * (2 ^ s * a ^ 2 * (u - 2 * v)) := by
    rw [pow_succ, pow_mul, hs, pow_mul, he, he']
    simp [block, b, Zsqrtd.re_mul]; ring
  change (b ^ _).re = 1 ∨ (b ^ _).re = -1 at h
  rw [hbr] at h
  have hne : 2 ^ s * a ^ 2 * (u - 2 * v) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by positivity) (pow_ne_zero _ ha)) (by omega)
  omega

-- Real parts of odd powers are multiples of the real part of the base.
private theorem re_dvd_odd_pow (g : GaussianInt) (k : ℕ) : g.re ∣ (g ^ (2 * k + 1)).re := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨j, hj⟩ := ih
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, sq g]
    refine ⟨j * (g.re * g.re - g.im * g.im) - (g ^ (2 * k + 1)).im * (2 * g.im), ?_⟩
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, hj]
    ring

private theorem exists_pow_eq_and_norm_eq {q z x : ℕ} (hq : Odd q) (hx : Odd x)
    (h : q ^ x = 1 + z ^ 2) : ∃ g : GaussianInt,
      g ^ x = (⟨1, (z : ℤ)⟩ : GaussianInt) ∧ g.norm = (q : ℤ) := by
  let u : GaussianInt := ⟨1, z⟩
  have hN : u.norm = (q : ℤ) ^ x := by
    have hh : (q : ℤ) ^ x = 1 + (z : ℤ) ^ 2 := by exact_mod_cast h
    rw [hh]; change 1 * 1 - -1 * (z : ℤ) * z = _; ring
  have hc : IsCoprime u (star u) := by
    apply EuclideanDomain.isCoprime_of_dvd
    · intro h0; exact one_ne_zero (congrArg Zsqrtd.re h0.1 : (1 : ℤ) = 0)
    · intro d hd _ h₁ h₂
      have hsum : u + star u = 2 := by ext <;> simp [u]
      have h₄ := Zsqrtd.natAbs_norm_dvd_of_dvd (hsum ▸ dvd_add h₁ h₂)
      change d.norm.natAbs ∣ 4 at h₄
      have hq' := Zsqrtd.natAbs_norm_dvd_of_dvd h₁
      rw [hN, Int.natAbs_pow, Int.natAbs_natCast] at hq'
      have hcop : Nat.Coprime 4 (q ^ x) := by
        simpa using ((Nat.coprime_two_left.mpr hq).pow_left 2).pow_right x
      exact hd (Zsqrtd.norm_eq_one_iff.mp (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd h₄ hq')))
  have hprod : u * star u = (q : GaussianInt) ^ x := by
    rw [← Zsqrtd.norm_eq_mul_conj, hN]; push_cast; rfl
  obtain ⟨g, e, he⟩ := exists_associated_pow_of_mul_eq_pow' hc hprod
  have he4 : (e : GaussianInt) ^ 4 = 1 := by
    rcases (GaussianInt.gaussianInt_isUnit_iff _).mp e.isUnit with hh | hh | hh | hh <;>
      rw [hh] <;> decide
  have hxx : x * x % 4 = 1 := by
    obtain ⟨a, rfl⟩ := hx
    rw [Nat.mul_mod]
    have ha : (2 * a + 1) % 4 = 1 ∨ (2 * a + 1) % 4 = 3 := by omega
    rcases ha with ha | ha <;> rw [ha]
  have hpow : ((e : GaussianInt) ^ x) ^ x = e := by
    rw [← pow_mul, ← Nat.mod_add_div (x * x) 4, pow_add, hxx, pow_mul, he4, one_pow,
      mul_one, pow_one]
  let b := g * (e : GaussianInt) ^ x
  have hb : b ^ x = u := by simpa only [b, mul_pow, hpow] using he
  refine ⟨b, hb, ?_⟩
  have hnorm := congrArg Zsqrtd.norm hb
  rw [Zsqrtd.norm_pow, hN] at hnorm
  have hx0 : x ≠ 0 := by obtain ⟨k, hk⟩ := hx; omega
  exact (pow_left_inj₀ (GaussianInt.norm_nonneg _) (by positivity) hx0).mp hnorm

/-- **Odd bases in the equation $q^x=1+z^2$.** Let $q,x,z$ be natural numbers with $q>1$
odd and $x>0$. If $q^x=1+z^2$, then $x=1$.

Source: V.-A. Lebesgue, *Sur l’impossibilité, en nombres entiers, de l’équation*
$x^m=y^2+1$, Nouvelles annales de mathématiques, series 1, 9 (1850), pp. 178–181.
The statement here is the odd-base case. -/
public theorem eq_one_of_pow_eq_one_add_sq {q x z : ℕ} (hq : Odd q) (hq1 : 1 < q) (hx : x ≠ 0)
    (h : q ^ x = 1 + z ^ 2) : x = 1 := by
  rcases Nat.even_or_odd x with ⟨m, rfl⟩ | ho
  · have hsq : (q ^ m) ^ 2 = 1 + z ^ 2 := by simpa [pow_add, sq] using h
    have hz : z < q ^ m := by
      by_contra! hc
      have := Nat.pow_le_pow_left hc 2
      omega
    have hle : z + 1 ≤ q ^ m := by omega
    have hle' := Nat.pow_le_pow_left hle 2
    have hz0 : z = 0 := by nlinarith only [hle', hsq]
    have hgt : 1 < q ^ (m + m) := one_lt_pow₀ hq1 hx
    simp [hz0] at h
    omega
  · obtain ⟨g, hg, hnorm⟩ := exists_pow_eq_and_norm_eq hq ho h
    obtain ⟨k, rfl⟩ := ho
    have h₁ : (g ^ (2 * k + 1)).re = 1 := congrArg Zsqrtd.re hg
    have hd := re_dvd_odd_pow g k
    rw [h₁] at hd
    have hu := Int.isUnit_iff.mp (isUnit_of_dvd_one hd)
    have he : g.re * g.re - -1 * g.im * g.im = q := hnorm
    have hrs : g.re * g.re = 1 := by rcases hu with hr | hr <;> rw [hr] <;> decide
    rw [hrs] at he
    have hg0 : g.im ≠ 0 := by rintro hz; simp [hz] at he; omega
    have hev : Even g.im := by
      by_contra hh
      have hgodd := Int.not_even_iff_odd.mp hh
      have heven := hgodd.mul hgodd
      obtain ⟨b, hb⟩ := heven
      obtain ⟨d, hd⟩ := hq
      have hpar : 1 + g.im * g.im = 2 * (d : ℤ) + 1 := by
        rw [hd] at he; push_cast at he; linarith
      omega
    obtain ⟨a, ha'⟩ := hev
    have him' : g.im = 2 * a := by omega
    have ha : a ≠ 0 := by rintro rfl; simp at him'; contradiction
    suffices k = 0 by omega
    rcases hu with hr | hr
    · apply eq_zero_of_re_pow_eq_one_or_neg_one a ha k (Or.inl ?_)
      rwa [show (⟨1, 2 * a⟩ : GaussianInt) = g by ext <;> simp [hr, him']]
    · apply eq_zero_of_re_pow_eq_one_or_neg_one (-a) (neg_ne_zero.mpr ha) k (Or.inr ?_)
      rw [show (⟨1, 2 * -a⟩ : GaussianInt) = -g by ext <;> simp [hr, him'],
        (show Odd (2 * k + 1) from ⟨k, rfl⟩).neg_pow, Zsqrtd.re_neg, h₁]

-- If 25 divides 2·5^m, then y is 10 modulo 20, so 1181 divides 3^y+1.
private theorem five_exp_eq_one {m y : ℕ} (hm : m ≠ 0) (h : 2 * 5 ^ m = 3 ^ y + 1) : m = 1 := by
  by_contra hne
  have hm' : 2 ≤ m := by omega
  have hd : 25 ∣ 2 * 5 ^ m := dvd_mul_of_dvd_right (pow_dvd_pow 5 hm') 2
  rw [h] at hd
  have hmod : (3 : ZMod 25) ^ y + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have power_period {R : Type} [Monoid R] (a : R) (ha : a ^ 20 = 1) :
      a ^ y = a ^ (y % 20) := by
    conv_lhs => rw [← Nat.mod_add_div y 20, pow_add, pow_mul, ha, one_pow, mul_one]
  rw [power_period _ (by decide)] at hmod
  have hy : y % 20 = 10 := by
    have hlt := Nat.mod_lt y (by decide : 0 < 20)
    generalize y % 20 = r at hmod hlt ⊢
    interval_cases r <;> first | rfl | exact absurd hmod (by decide)
  have hd' : 1181 ∣ 3 ^ y + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [power_period _ (by decide), hy]; decide
  rw [← h] at hd'
  have hc : Nat.Coprime 1181 (2 * 5 ^ m) :=
    (by decide : Nat.Coprime 1181 2).mul_right ((by decide : Nat.Coprime 1181 5).pow_right m)
  exact (by decide : (1181 : ℕ) ≠ 1) (hc.eq_one_of_dvd hd')

private theorem sub_eq_one_and_double_eq {p q m y z : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hp3 : 2 < p) (hm : m ≠ 0) (h : (q ^ m) ^ 2 = p ^ y + z ^ 2) :
    q ^ m - z = 1 ∧ 2 * q ^ m = p ^ y + 1 := by
  let b := q ^ m
  have hb : 1 < b := one_lt_pow₀ hq.one_lt hm
  have hz : z < b := by
    by_contra! hc
    have := Nat.pow_le_pow_left hc 2
    have ht := pow_pos hp.pos y
    change b ^ 2 = _ at h
    omega
  have hf : (b - z) * (b + z) = p ^ y := by
    rw [mul_comm, ← Nat.pow_two_sub_pow_two, show b ^ 2 = _ from h, Nat.add_sub_cancel]
  obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro _ hf)
  obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro_left _ hf)
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht; omega
  have hsmall : b - z = 1 := by
    by_contra hc
    have hs0 : s ≠ 0 := by rintro rfl; simp_all
    have hd := dvd_add (hs ▸ dvd_pow_self p hs0) (ht ▸ dvd_pow_self p ht0)
    rw [show b - z + (b + z) = 2 * b by omega] at hd
    rcases hp.dvd_mul.mp hd with htwo | hb'
    · exact (Nat.not_dvd_of_pos_of_lt (by decide) hp3) htwo
    · exact hne (Nat.prime_eq_prime_of_dvd_pow hp hq hb')
  rw [hsmall, one_mul] at hf
  exact ⟨hsmall, by change 2 * b = _; omega⟩

/-- **Positive-exponent solutions of $q^x=p^y+z^2$ with $q\equiv-1\pmod p$.** Let $p,q$ be
distinct primes with $p\equiv3\pmod4$ and $q\equiv-1\pmod p$. If $x,y,z$ are natural
numbers with $x,y>0$ and $q^x=p^y+z^2$, then $p=3$ and there is a natural number $m$ with
$x=2m$, $q^m-z=1$, and $2q^m=p^y+1$.

Source: S. Choudhury and N. K. Sarma, INTEGERS 26 (2026), Article A87, proof of Theorem 8,
pp. 7–8, for the difference-of-squares factorization. The general statement is proved here. -/
public theorem constraints_of_pow_sub_pow {p q x y z : ℕ} [Fact p.Prime]
    (hq : q.Prime) (hne : p ≠ q) (hp4 : p % 4 = 3) (hqp : (q : ZMod p) = -1)
    (hx : x ≠ 0) (hy : y ≠ 0) (h : q ^ x = p ^ y + z ^ 2) :
    p = 3 ∧ ∃ m, x = m + m ∧ q ^ m - z = 1 ∧ 2 * q ^ m = p ^ y + 1 := by
  have hp : p.Prime := Fact.out
  have he : Even x := (Nat.even_or_odd x).resolve_right fun ho => by
    have hm := congrArg (Nat.cast : ℕ → ZMod p) h
    simp only [Nat.cast_add, Nat.cast_pow, ZMod.natCast_self, zero_pow hy, zero_add,
      hqp, ho.neg_one_pow] at hm
    exact (ZMod.exists_sq_eq_neg_one_iff.mp ⟨_, hm.trans (pow_two _)⟩) hp4
  obtain ⟨m, rfl⟩ := he
  have hfac := sub_eq_one_and_double_eq hp hq hne (by omega) (m := m) (by omega)
    (show (q ^ m) ^ 2 = _ by simpa only [pow_two, pow_add] using h)
  refine ⟨?_, m, rfl, hfac⟩
  have hmod := congrArg (Nat.cast : ℕ → ZMod p) hfac.2
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    ZMod.natCast_self, zero_pow hy, zero_add, hqp] at hmod
  rcases Nat.even_or_odd m with he | ho
  · rw [he.neg_one_pow, mul_one] at hmod
    exact False.elim (one_ne_zero (by linear_combination hmod : (1 : ZMod p) = 0))
  · rw [ho.neg_one_pow] at hmod
    have hh : ((3 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -hmod
    have hd := (ZMod.natCast_eq_zero_iff 3 p).mp hh
    exact ((Nat.dvd_prime Nat.prime_three).mp hd).resolve_left hp.ne_one

private theorem sol_eq_3_2_2_4 {p q x y z : ℕ} (hp : p.Prime) (hq : q.Prime) (hp4 : p % 4 = 3)
    (hqdef : q = 2 * p - 1) (hx : x ≠ 0) (hy : y ≠ 0) (h : q ^ x = p ^ y + z ^ 2) :
    (p, x, y, z) = (3, 2, 2, 4) := by
  have := Fact.mk hp
  have hqp : (q : ZMod p) = -1 := by
    rw [hqdef, Nat.cast_sub (by omega : 1 ≤ 2 * p), Nat.cast_mul, ZMod.natCast_self]; simp
  obtain ⟨hp', m, rfl, hfac⟩ := constraints_of_pow_sub_pow hq (by omega) hp4 hqp hx hy h
  subst p
  obtain rfl : q = 5 := hqdef
  obtain rfl : m = 1 := five_exp_eq_one (by omega) hfac.2
  obtain ⟨hs, ht⟩ := hfac
  norm_num at hs ht
  have hy' : 3 ^ y = (3 : ℕ) ^ 2 := by omega
  obtain rfl : y = 2 := (Nat.pow_right_injective (by decide : 2 ≤ 3)) hy'
  have hz : z = 4 := by omega
  simp [hz]

end prime_pair_pow_sub_pow_eq_sq_iff

/-- **Squares of the form $(2p - 1)^x - p^y$ for prime pairs.** Let $p$ be a prime with
$p \equiv 3 \pmod 4$ such that $2p - 1$ is prime. Then non-negative integers $x$, $y$ and $z$
satisfy $(2p - 1)^x - p^y = z^2$ if and only if $(x, y, z) = (0, 0, 0)$, or $p = 3$ and
$(x, y, z) = (2, 2, 4)$, or $p = 2t^2 + 1$ for some non-negative integer $t$ and
$(x, y, z) = (1, 0, 2t)$.

In the last family the two primes are $p = 2t^2 + 1$ and $2p - 1 = 4t^2 + 1$.

Source: Jing Zhang and Yuan Li, *On the Equation (-1)^α p^x + (-1)^β (2^k(2p - 1))^y = z^2 for
Prime Pairs (p, 2p - 1)*, INTEGERS 24 (2024), Article A64, Theorem 4. -/
public theorem prime_pair_pow_sub_pow_eq_sq_iff {p : ℕ} (hp : p.Prime) (hq : (2 * p - 1).Prime)
    (hp4 : p % 4 = 3) (x y z : ℕ) :
    (2 * (p : ℤ) - 1) ^ x - (p : ℤ) ^ y = (z : ℤ) ^ 2 ↔
      (x, y, z) = (0, 0, 0) ∨ (p, x, y, z) = (3, 2, 2, 4) ∨
        ∃ t : ℕ, p = 2 * t ^ 2 + 1 ∧ x = 1 ∧ y = 0 ∧ z = 2 * t := by
  constructor
  · intro hh
    let q := 2 * p - 1
    have hq' : (q : ℤ) = 2 * (p : ℤ) - 1 := by
      simp [q, Nat.cast_sub (by omega : 1 ≤ 2 * p)]
    have h : q ^ x = p ^ y + z ^ 2 := by
      zify; rw [hq']; linarith
    by_cases hx : x = 0
    · subst x
      rw [pow_zero] at h
      have hy : y = 0 := by
        by_contra hc
        have := one_lt_pow₀ hp.one_lt hc
        omega
      subst y; simp at h
      simp [h]
    by_cases hy : y = 0
    · subst y
      rw [pow_zero] at h
      have hqo : Odd q := ⟨q / 2, by dsimp [q]; omega⟩
      obtain rfl : x = 1 := prime_pair_pow_sub_pow_eq_sq_iff.eq_one_of_pow_eq_one_add_sq
        hqo hq.one_lt hx h
      rw [pow_one] at h
      have hsq : z ^ 2 % 4 = 0 := by omega
      have heven : z % 2 = 0 := by
        have hz : z ^ 2 % 2 = 0 := by omega
        rw [pow_two, Nat.mul_mod] at hz
        rcases Nat.mod_two_eq_zero_or_one z with he | ho
        · exact he
        · simp [ho] at hz
      let t := z / 2
      have ht : z = 2 * t := by dsimp [t]; omega
      refine Or.inr (Or.inr ⟨t, ?_, rfl, rfl, ht⟩)
      have hd : q + 1 = 2 * p := by dsimp [q]; omega
      rw [ht] at h
      nlinarith only [h, hd]
    · exact Or.inr (Or.inl (prime_pair_pow_sub_pow_eq_sq_iff.sol_eq_3_2_2_4 hp hq hp4 rfl hx hy h))
  · simp only [Prod.mk.injEq]
    rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨t, rfl, rfl, rfl, rfl⟩)
    · norm_num
    · norm_num
    · push_cast; ring

end MetaMathlibExt
