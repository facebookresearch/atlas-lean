/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
import MathlibExt.NumberTheory.PrimePowAddOneEqSq
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Squares of the form $p\cdot3^x+p^y$ for primes congruent to two modulo three

## References

* M. Buosi, G. S. Ferreira and A. L. P. Porto, [*On the exponential Diophantine equation $p\cdot3^x+p^y=z^2$ with $p$ a prime number*](https://arxiv.org/pdf/2308.10043v1#page=5),
  Theorems 1.13 and 1.15, pp. 5–6.
-/

namespace Nat

-- A second factor p in the second summand would force p to divide 3.
private theorem exponent_le_one {p x y z : ℕ} (hp : p.Prime) (hne : p ≠ 3)
    (h : p * 3 ^ x + p ^ y = z ^ 2) : y ≤ 1 := by
  by_contra! H
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ y)
  have ha : p ∣ z := hp.dvd_of_dvd_pow (h ▸ dvd_add (dvd_mul_right _ _) (dvd_pow_self _ (by omega)))
  obtain ⟨u, rfl⟩ := ha
  rw [ht, pow_add, mul_pow, sq p] at h
  have eq : p * (3 ^ x + p * p ^ t) = p * (p * u ^ 2) := by linear_combination h
  have e := Nat.eq_of_mul_eq_mul_left hp.pos eq
  have d : p ∣ 3 ^ x + p * p ^ t := e ▸ dvd_mul_right _ _
  have hd : p ∣ 3 ^ x := (Nat.dvd_add_iff_left (dvd_mul_right p (p ^ t))).mpr d
  exact hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow hd))

private theorem root_factor {p x z : ℕ} (hp : p.Prime) (h₃ : 3 < p) (hmod : p % 3 = 2)
    (h : p * 3 ^ x + 1 = z ^ 2) : 3 ^ x + 2 = p ∧ z + 1 = p := by
  have hx : x ≠ 0 := by
    rintro rfl
    have H := (MetaMathlibExt.prime_pow_add_one_eq_sq_iff hp 1 z).mp (by simpa using h)
    simp only [Prod.mk.injEq] at H; omega
  have hdvd : 3 ∣ 3 ^ x := dvd_pow_self 3 hx
  have hz : 2 < z := by
    have h1 : 0 < 3 ^ x := by positivity
    by_contra! hz
    interval_cases z <;> norm_num at h <;> nlinarith [Nat.mul_le_mul_left p h1]
  have he : (z - 1) * (z + 1) = p * 3 ^ x := by
    have H := Nat.sub_add_cancel (by omega : 1 ≤ z)
    nlinarith [congrArg (fun n : ℕ ↦ n * (z + 1)) H]
  have pick {v : ℕ} (hv : 1 < v) (hd : v ∣ p * 3 ^ x) (hcop : ¬3 ∣ v) : v = p := by
    have hc := (Nat.prime_three.coprime_iff_not_dvd.mpr hcop).symm.pow_right x
    exact ((Nat.dvd_prime hp).mp (hc.dvd_of_dvd_mul_right hd)).resolve_left (by omega)
  by_cases H : 3 ∣ z + 1
  · have E := pick (v := z - 1) (by omega) (Dvd.intro _ he) (by omega)
    have h' : z + 1 = 3 ^ x := Nat.eq_of_mul_eq_mul_left hp.pos (E ▸ he)
    omega
  · have E := pick (v := z + 1) (by omega) (Dvd.intro_left _ he) H
    rw [E, mul_comm (z - 1) p] at he
    have h' := Nat.eq_of_mul_eq_mul_left hp.pos he
    omega

/-- **Prime-weighted powers of three giving a square.** For a prime $p>3$ congruent to $2$
modulo $3$, the nonnegative solutions of $p\cdot3^x+p^y=z^2$ are precisely those with $y=0$,
$3^x=p-2$, and $z=p-1$.

Source: M. Buosi, G. S. Ferreira and A. L. P. Porto, [*On the exponential Diophantine equation $p\cdot3^x+p^y=z^2$ with $p$ a prime number*](https://arxiv.org/pdf/2308.10043v1#page=5),
Theorem 1.13, pp. 5–6. -/
public theorem prime_mul_three_pow_add_pow_eq_sq_iff {p : ℕ} (hp : p.Prime) (h₃ : 3 < p)
    (hmod : p % 3 = 2) (x y z : ℕ) :
    p * 3 ^ x + p ^ y = z ^ 2 ↔ y = 0 ∧ 3 ^ x + 2 = p ∧ z + 1 = p := by
  constructor
  · intro h
    have hy := exponent_le_one hp (by omega) h
    interval_cases y
    · simp only [pow_zero] at h; exact ⟨rfl, root_factor hp h₃ hmod h⟩
    · simp only [pow_one] at h
      by_cases hx : x = 0
      · subst x; simp only [pow_zero, mul_one] at h
        have hd := hp.dvd_of_dvd_pow (h ▸ dvd_add (dvd_refl p) (dvd_refl p))
        obtain ⟨u, rfl⟩ := hd
        have e : p * 2 = p * (p * u ^ 2) := by nlinarith only [h]
        have := Nat.eq_of_mul_eq_mul_left hp.pos e
        have hd : p ∣ 2 := this ▸ dvd_mul_right _ _
        exact (not_le_of_gt h₃ ((Nat.le_of_dvd (by decide : 0 < 2) hd).trans (by decide))).elim
      · have H := congrArg (Nat.cast : ℕ → ZMod 3) h
        have hp' : (p : ZMod 3) = 2 := (ZMod.natCast_eq_natCast_iff p 2 3).mpr hmod
        push_cast at H
        rw [show (3 : ZMod 3) = 0 by decide, zero_pow hx, mul_zero, zero_add, hp'] at H
        exact ((show ∀ v : ZMod 3, 2 ≠ v ^ 2 by decide) z H).elim
  · rintro ⟨rfl, he, hz⟩; simp only [pow_zero]
    nlinarith [congrArg (fun t : ℕ ↦ t * p) he, congrArg (fun t : ℕ ↦ t ^ 2) hz]

/-- **The prime-two endpoint.** Among nonnegative integers, $2\cdot3^x+2^y=z^2$ has only
the solution $(x,y,z)=(0,1,2)$.

Source: M. Buosi, G. S. Ferreira and A. L. P. Porto, [*On the exponential Diophantine equation $p\cdot3^x+p^y=z^2$ with $p$ a prime number*](https://arxiv.org/pdf/2308.10043v1#page=6),
Theorem 1.15, p. 6. -/
public theorem two_mul_three_pow_add_two_pow_eq_sq_iff (x y z : ℕ) :
    2 * 3 ^ x + 2 ^ y = z ^ 2 ↔ (x, y, z) = (0, 1, 2) := by
  constructor
  · intro h
    have hy := exponent_le_one Nat.prime_two (by decide) h
    interval_cases y
    · have H := congrArg (Nat.cast : ℕ → ZMod 4) h
      have ho : Odd (3 ^ x) := (by decide : Odd (3 : ℕ)).pow
      obtain ⟨k, hk⟩ := ho
      rw [hk] at H; push_cast at H
      have he : (3 : ZMod 4) = (z : ZMod 4) ^ 2 := by
        calc _ = 2 * (2 * (k : ZMod 4) + 1) + 2 ^ 0 := by
               ring_nf; rw [show (4 : ZMod 4) = 0 by decide]; simp
             _ = _ := H
      exact ((show ∀ v : ZMod 4, 3 ≠ v ^ 2 by decide) z he).elim
    · by_cases hx : x = 0
      · subst x; norm_num at h; have : z = 2 := by nlinarith
        simp [this]
      · have H := congrArg (Nat.cast : ℕ → ZMod 3) h
        push_cast at H
        rw [show (3 : ZMod 3) = 0 by decide, zero_pow hx] at H
        exact ((show ∀ v : ZMod 3, 2 * 0 + 2 ^ 1 ≠ v ^ 2 by decide) z H).elim
  · intro e; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl, rfl⟩ := e; decide

end Nat
