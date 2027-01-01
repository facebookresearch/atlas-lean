/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Primality
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic

/-! # The first failed lifts of two mutual Wieferich pairs -/

namespace MetaMathlibExt
private lemma power (a k n b : ℕ) (h : Nat.powMod a k n = b % n) : (a:ZMod n)^k=b := by
  rw [← Nat.cast_pow,ZMod.natCast_eq_natCast_iff]; exact (Nat.powMod_def ..).symm.trans h
private lemma nonone (a k n : ℕ) (h : Nat.powMod a k n ≠ 1 % n) : (a:ZMod n)^k≠1 := by
  intro e; apply h; rw [Nat.powMod_def]
  exact (ZMod.natCast_eq_natCast_iff _ 1 n).mp (by simpa using e)
private lemma prime55889 : Nat.Prime 55889 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 499] }])
private lemma prime1006003 : Nat.Prime 1006003 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 55889] }]) [prime55889]
private lemma prime1429 : Nat.Prime 1429 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 17] }])
private lemma prime1523 : Nat.Prime 1523 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 761] }])
private lemma prime30469139 : Nat.Prime 30469139 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 1429, 1523] }])
    [prime1429,prime1523]
private lemma prime1645333507 : Nat.Prime 1645333507 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 30469139] }])
    [prime30469139]
private lemma ord {a n d : ℕ} (one : Nat.powMod a d n = 1 % n)
    (except : ∀ p, p.Prime → p ∣ d → Nat.powMod a (d / p) n ≠ 1 % n) : orderOf (a:ZMod n)=d := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by simpa using power a d n 1 one)
  intro p hp h; exact nonone a (d/p) n (except p hp h)
private lemma row0 :
    (3:ZMod (1006003^2))^(1006003-1)=1 ∧
    (3:ZMod (1006003^3))^(1006003-1)=1+708560*1006003^2 ∧
    (3:ZMod (1006003^3))^(1006003-1)≠1 ∧ orderOf (3:ZMod 1006003)=1006002 ∧
    orderOf (3:ZMod (1006003^2))=1006002 ∧ orderOf (3:ZMod (1006003^3))=1012041030006 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact power 3 _ _ 1 (by decide +kernel)
  · exact power 3 _ _ 717092505034537041 (by decide +kernel)
  · exact nonone 3 _ _ (by decide +kernel)
  · apply ord (by decide +kernel); intro p hp h
    change p∣2*3*3*55889 at h
    simp only [hp.dvd_mul,or_assoc,
      (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)),
      (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)),
      (Nat.prime_dvd_prime_iff_eq hp prime55889)] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
  · apply ord (by decide +kernel); intro p hp h
    change p∣2*3*3*55889 at h
    simp only [hp.dvd_mul,or_assoc,
      (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)),
      (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)),
      (Nat.prime_dvd_prime_iff_eq hp prime55889)] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
  · apply ord (by decide +kernel); intro p hp h
    change p∣2*3*3*55889*1006003 at h
    simp only [hp.dvd_mul,or_assoc,
      (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)),
      (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)),
      (Nat.prime_dvd_prime_iff_eq hp prime55889),
      (Nat.prime_dvd_prime_iff_eq hp prime1006003)] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private lemma row1 :
    (1006003:ZMod (3^2))^(3-1)=1 ∧
    (1006003:ZMod (3^3))^(3-1)=1+2*3^2 ∧
    (1006003:ZMod (3^3))^(3-1)≠1 ∧ orderOf (1006003:ZMod 3)=1 ∧
    orderOf (1006003:ZMod (3^2))=1 ∧ orderOf (1006003:ZMod (3^3))=3 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact power 1006003 _ _ 1 (by decide +kernel)
  · exact power 1006003 _ _ 19 (by decide +kernel)
  · exact nonone 1006003 _ _ (by decide +kernel)
  · apply ord (by decide +kernel); intro p hp h; exact (hp.not_dvd_one h).elim
  · apply ord (by decide +kernel); intro p hp h; exact (hp.not_dvd_one h).elim
  · apply ord (by decide +kernel); intro p hp h
    change p∣3 at h
    simp only [
      (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3))] at h
    subst p; decide +kernel
private lemma row2 :
    (5:ZMod (1645333507^2))^(1645333507-1)=1 ∧
    (5:ZMod (1645333507^3))^(1645333507-1)=1+1624266569*1645333507^2 ∧
    (5:ZMod (1645333507^3))^(1645333507-1)≠1 ∧ orderOf (5:ZMod 1645333507)=1645333506 ∧
    orderOf (5:ZMod (1645333507^2))=1645333506 ∧
    orderOf (5:ZMod (1645333507^3))=2707122347611585542 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact power 5 _ _ 1 (by decide +kernel)
  · exact power 5 _ _ 4397088330090755603229972882 (by decide +kernel)
  · exact nonone 5 _ _ (by decide +kernel)
  · apply ord (by decide +kernel); intro p hp h
    change p∣2*3*3*3*30469139 at h
    simp only [hp.dvd_mul,or_assoc,
      (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)),
      (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)),
      (Nat.prime_dvd_prime_iff_eq hp prime30469139)] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · apply ord (by decide +kernel); intro p hp h
    change p∣2*3*3*3*30469139 at h
    simp only [hp.dvd_mul,or_assoc,
      (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)),
      (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)),
      (Nat.prime_dvd_prime_iff_eq hp prime30469139)] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · apply ord (by decide +kernel); intro p hp h
    change p∣2*3*3*3*30469139*1645333507 at h
    simp only [hp.dvd_mul,or_assoc,
      (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)),
      (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)),
      (Nat.prime_dvd_prime_iff_eq hp prime30469139),
      (Nat.prime_dvd_prime_iff_eq hp prime1645333507)] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
private lemma row3 :
    (1645333507:ZMod (5^2))^(5-1)=1 ∧
    (1645333507:ZMod (5^3))^(5-1)=1+1*5^2 ∧
    (1645333507:ZMod (5^3))^(5-1)≠1 ∧ orderOf (1645333507:ZMod 5)=4 ∧
    orderOf (1645333507:ZMod (5^2))=4 ∧ orderOf (1645333507:ZMod (5^3))=20 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact power 1645333507 _ _ 1 (by decide +kernel)
  · exact power 1645333507 _ _ 26 (by decide +kernel)
  · exact nonone 1645333507 _ _ (by decide +kernel)
  · apply ord (by decide +kernel); intro p hp h
    change p∣2*2 at h
    simp only [hp.dvd_mul,
      (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2))] at h
    rcases h with rfl|rfl <;> decide +kernel
  · apply ord (by decide +kernel); intro p hp h
    change p∣2*2 at h
    simp only [hp.dvd_mul,
      (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2))] at h
    rcases h with rfl|rfl <;> decide +kernel
  · apply ord (by decide +kernel); intro p hp h
    change p∣2*2*5 at h
    simp only [hp.dvd_mul,or_assoc,
      (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)),
      (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5))] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel

/-- **Two mutual Wieferich pairs first fail their Fermat congruences at the prime cubes.**
The pairs $(p,q)=(3,1006003)$ and $(5,1645333507)$ satisfy $p^{q-1}\equiv1\pmod{q^2}$ and
$q^{p-1}\equiv1\pmod{p^2}$. For each ordered pair $(a,\ell)$ of base and prime modulus, the
multiplicative orders of $a$ modulo $\ell,\ell^2,\ell^3$ are $(d,d,\ell d)$, and
$a^{\ell-1}\equiv1+c\ell^2\not\equiv1\pmod{\ell^3}$, where $(d,c)$ is $(1006002,708560)$ for
$(a,\ell)=(3,1006003)$, $(1,2)$ for $(1006003,3)$, $(1645333506,1624266569)$ for
$(5,1645333507)$ and $(4,1)$ for $(1645333507,5)$. All four primes are certified prime.

Source: K. Conrad, [*Wieferich primes*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/wieferich-primes.pdf),
§4, p. 3. The two pairs are stated there; orders, coefficients $c$ and certificates are derived
here. -/
public theorem the_first_failed_lifts_of_two_mutual_wieferich_pairs :
    let row (a l d c : ℕ) := (a:ZMod (l^2))^(l-1)=1 ∧ (a:ZMod (l^3))^(l-1)=1+c*l^2 ∧
      (a:ZMod (l^3))^(l-1)≠1 ∧ orderOf (a:ZMod l)=d ∧ orderOf (a:ZMod (l^2))=d ∧
      orderOf (a:ZMod (l^3))=d*l
    Nat.Prime 3 ∧ Nat.Prime 1006003 ∧ Nat.Prime 5 ∧ Nat.Prime 1645333507 ∧
    row 3 1006003 1006002 708560 ∧ row 1006003 3 1 2 ∧
    row 5 1645333507 1645333506 1624266569 ∧ row 1645333507 5 4 1 := by
  exact ⟨by decide,prime1006003,by decide,prime1645333507,row0,row1,row2,row3⟩

end MetaMathlibExt
