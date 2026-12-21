/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
import MathlibExt.NumberTheory.NumberField.Cyclotomic.Unramified
import Mathlib.Tactic.NormNum

/-!
# Prime support of the discriminant of a cyclotomic field

## References

* P. L. Clark, [*8430 Handout 5*](https://web.archive.org/web/20140323191912id_/http://math.uga.edu/~pete/8430notes5.pdf),
  Example 5.1.1.2, p. 3.
-/

namespace MetaMathlibExt
open NumberField Ideal IsCyclotomicExtension.Rat
open scoped NumberField

/-- **The prime divisors of the field discriminant for odd or four-divisible cyclotomic order.**
Let $n$ be positive and either odd or divisible by four. For a primitive $n$th root of unity
$\zeta_n$, a rational prime $p$ divides the field discriminant of $\mathbb Q(\zeta_n)$ exactly
when $p$ divides $n$. The discriminant here is that of the ring of integers.

Source: P. L. Clark, [*8430 Handout 5*](https://web.archive.org/web/20140323191912id_/http://math.uga.edu/~pete/8430notes5.pdf),
Example 5.1.1.2, p. 3, gives this description with the stated restriction on $n$. -/
public theorem cyclotomic_discriminant_prime_support {n p : ℕ} (hn : 0 < n) (h : Odd n ∨ 4 ∣ n)
    (hp : p.Prime) (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {n} ℚ K] :
    (p : ℤ) ∣ NumberField.discr K ↔ p ∣ n := by
  let : NeZero n := ⟨hn.ne'⟩; let : Fact p.Prime := ⟨hp⟩
  have pi : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr hp
  have crit := NumberField.not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) pi
  constructor
  · intro hd; by_contra H; exact crit.mpr (isUnramifiedIn_of_not_dvd hp K H) hd
  · intro hd; by_contra H; have un := crit.mp H
    let P : Ideal ℤ := Ideal.span {(p:ℤ)}
    have pprime : P.IsPrime := (span_singleton_prime pi.ne_zero).mpr pi
    let : P.IsMaximal := pprime.isMaximal (span_singleton_eq_bot.not.mpr pi.ne_zero)
    obtain ⟨Q,hQ,hQP⟩ := exists_maximal_ideal_liesOver_of_isIntegral (S:=𝓞 K) P
    have h1 := un.ramificationIdx_eq_one hQP
    let m := n/p^(n.factorization p)
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (hp.factorization_pos_of_dvd hn.ne' hd).ne'
    change n.factorization p=k+1 at hk
    have hnm : n=p^(k+1)*m := by rw [← hk]; exact (Nat.ordProj_mul_ordCompl_eq_self n p).symm
    have hm : ¬p ∣ m := Nat.not_dvd_ordCompl hp hn.ne'
    have Hidx := ramificationIdx_eq n K Q hnm hm
    rw [Hidx] at h1
    have hpow := Nat.eq_one_of_mul_eq_one_right h1
    have hsub := Nat.eq_one_of_mul_eq_one_left h1
    have hp2 : p=2 := by have := hp.two_le; omega
    subst p; have hk0 : k=0 := by by_contra hh; have := Nat.one_lt_pow hh (by decide : 1<2); omega
    rw [hk0] at hnm; norm_num at hnm; rcases h with ⟨a,ha⟩|h <;> omega

end MetaMathlibExt
