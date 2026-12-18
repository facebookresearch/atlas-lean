/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Power sums on prime-power blocks and the Carlitz–von Staudt congruence

## References

* J. Sondow and E. Tsukerman, [*The p-adic order of power sums, the Erdős–Moser equation, and Bernoulli numbers*](https://arxiv.org/abs/1401.0322v1),
  Corollary 2, p. 4, and Theorem 11, p. 16.
-/

namespace MetaMathlibExt

open Finset

private abbrev R (m n : ℕ) := ∑ j ∈ range m, (j : ℤ)^n

private lemma blocks {A : Type*} [AddCommMonoid A] (f : ℕ → A) (L q : ℕ) :
    ∑ j ∈ range (q*L), f j = ∑ i ∈ range q, ∑ j ∈ range L, f (i*L+j) := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

private lemma prime_base (p n : ℕ) (hp : p.Prime) (hn : 0 < n) :
    R p n ≡ (if p-1 ∣ n then -1 else 0) [ZMOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply (ZMod.intCast_eq_intCast_iff ..).mp
  simp only [R,Int.cast_sum,Int.cast_pow,Int.cast_natCast]
  rw [sum_range_eq_add_Ico _ hp.pos,Nat.cast_zero,zero_pow hn.ne',zero_add]
  have H : (∑ v ∈ Ico 1 p, (v : ZMod p)^n) = ∑ u : (ZMod p)ˣ, (u : ZMod p)^n :=
    sum_bij' (fun v hv ↦ Units.mk0 (v : ZMod p) (mt (ZMod.natCast_eq_zero_iff v p).mp (by
      exact Nat.not_dvd_of_pos_of_lt (mem_Ico.mp hv).1 (mem_Ico.mp hv).2)))
      (fun u _ ↦ (u : ZMod p).val)
      (fun _ _ ↦ mem_univ _) (fun u _ ↦ by grind [u.ne_zero,ZMod.val_ne_zero,ZMod.val_lt])
      (fun v hv ↦ by simp [ZMod.val_cast_of_lt (mem_Ico.mp hv).2])
      (fun u _ ↦ Units.ext (ZMod.natCast_zmod_val _)) (fun _ _ ↦ rfl)
  rw [H,FiniteField.sum_pow_units,ZMod.card]; split_ifs <;> simp

private lemma linear_shift {A : Type*} [CommRing A] (x h : A) (hh : h * h = 0) (n : ℕ) :
    (x+h)^n = x^n + h*n*x^(n-1) := by
  cases n with
  | zero => simp
  | succ n =>
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ (x+h),ih, Nat.succ_sub_one, Nat.succ_sub_one, Nat.cast_succ, Nat.cast_succ]
      rw [pow_succ x (n+1),pow_succ x n]; push_cast; linear_combination x^n*(n+1)*hh

private lemma lift_block (p L n : ℕ) (hp : p.Prime) (hL : p ∣ L) (hpar : Odd p ∨ Even n) :
    R (p*L) n ≡ (p : ℤ)*R L n [ZMOD (p*L:ℕ)] := by
  let M := p*L
  have hsq : (L : ZMod M)*(L : ZMod M) = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (L*L) M).mpr (mul_dvd_mul_right hL L)
  have hdiv : p ∣ n * ∑ i ∈ range p, i := by
    rcases hp.eq_two_or_odd with rfl | ho
    · have he : Even n := hpar.resolve_left (by decide)
      exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp he) _
    · have hh : Even (p-1) := Nat.even_iff.mpr (by omega)
      obtain ⟨k,hk⟩ := hh
      have hsum := sum_range_id_mul_two p
      rw [hk,mul_add] at hsum
      exact dvd_mul_of_dvd_right (show p ∣ ∑ i ∈ range p, i from ⟨k,by omega⟩) _
  have hz : (L : ZMod M)*(n : ZMod M)*∑ i ∈ range p, (i : ZMod M) = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (L*(n*∑ i ∈ range p,i)) M).mpr
      (by rw [show M = L*p by dsimp [M]; ac_rfl]; exact mul_dvd_mul_left L hdiv)
    push_cast at h; simpa only [mul_assoc] using h
  apply (ZMod.intCast_eq_intCast_iff _ _ M).mp
  simp only [R,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
    blocks (fun j ↦ (j : ZMod M)^n) L p]
  rw [sum_comm,Finset.mul_sum]; apply sum_congr rfl; intro j hj
  push_cast
  have H (i : ℕ) : ((i : ZMod M)*L+j)^n = (j:ZMod M)^n + i*((L:ZMod M)*n*j^(n-1)) := by
    rw [add_comm,linear_shift (j:ZMod M) ((i:ZMod M)*L) (by linear_combination (i:ZMod M)^2*hsq)]
    ring
  simp_rw [H]; rw [sum_add_distrib,← sum_mul]; simp only [sum_const,card_range,nsmul_eq_mul]
  linear_combination (j:ZMod M)^(n-1)*hz

private lemma repeat_block (L q n : ℕ) : R (q*L) n ≡ (q : ℤ)*R L n [ZMOD L] := by
  apply (ZMod.intCast_eq_intCast_iff ..).mp
  simp only [R,Int.cast_sum,Int.cast_pow,Int.cast_natCast,Int.cast_mul,
    blocks (fun j ↦ (j : ZMod L)^n) L q]
  simp

private lemma local_full (p n a : ℕ) (hp : p.Prime) (hn : 0 < n) (h : Odd p ∨ Even n) :
    R (p^(a+1)) n ≡ (p:ℤ)^a*(if p-1 ∣ n then -1 else 0) [ZMOD (p^(a+1):ℕ)] := by
  induction a with
  | zero => simpa using prime_base p n hp hn
  | succ a ih =>
    have H := lift_block p (p^(a+1)) n hp (dvd_pow_self _ (by omega)) h
    have H' := ih.mul_left' (c := (p:ℤ))
    have he : p^(a+1+1) = p*p^(a+1) := pow_succ' ..
    rw [he]; push_cast; push_cast at H
    have he' : (p:ℤ)^(a+1)*(if p-1 ∣ n then -1 else 0) = p*(p^a*(if p-1 ∣ n then -1 else 0)) := by
      ring
    rw [he']; exact H.trans H'

/-- **Power sums on prime-power blocks.** Let $p$ be an odd prime, $n,q\ge1$, and $a\ge0$.
The sum of $j^n$ over $0\le j<p^{a+1}q$ is congruent modulo $p^{a+1}$ to $-p^a q$ if
$p-1$ divides $n$, and to zero otherwise. The same assertion holds for $p=2$ when $n$ is even.

Source: J. Sondow and E. Tsukerman, [*The p-adic order of power sums, the Erdős–Moser equation, and Bernoulli numbers*](https://arxiv.org/abs/1401.0322v1),
Corollary 2, p. 4, for odd primes; the even-exponent case at 2 is derived here. -/
public theorem prime_power_block_power_sum (p n a q : ℕ) (hp : p.Prime) (hn : 0 < n)
    (h : Odd p ∨ Even n) (_hq : 0 < q) :
    (∑ j ∈ range (p^(a+1)*q), (j : ℤ)^n) ≡
      (if p-1 ∣ n then -(p:ℤ)^a*q else 0) [ZMOD (p^(a+1):ℕ)] := by
  have H := (repeat_block (p^(a+1)) q n).trans ((local_full p n a hp hn h).mul_left q)
  change R _ _ ≡ _ [ZMOD _]; rw [mul_comm _ q]; convert H using 2; split_ifs <;> ring


/-- **Carlitz–von Staudt congruence for even powers.** For a positive modulus $M$ and a
positive even exponent $n$, the sum of $j^n$ over $0\le j<M$ is congruent modulo $M$ to
minus the sum of $M/p$ over primes $p$ dividing $M$ such that $p-1$ divides $n$.

Source: J. Sondow and E. Tsukerman, [*The p-adic order of power sums, the Erdős–Moser equation, and Bernoulli numbers*](https://arxiv.org/abs/1401.0322v1),
Theorem 11, p. 16 (even-exponent case of the Carlitz–von Staudt theorem). -/
public theorem carlitz_von_staudt_power_sum (M n : ℕ) (hM : 0 < M) (hn : 0 < n) (he : Even n) :
    (∑ j ∈ range M, (j : ℤ)^n) ≡
      -(∑ p ∈ M.primeFactors with p - 1 ∣ n, ((M / p : ℕ) : ℤ)) [ZMOD M] := by
  let T := M.primeFactors.filter (fun p ↦ p-1 ∣ n)
  change R M n ≡ -(∑ q ∈ T, ((M/q:ℕ):ℤ)) [ZMOD M]
  rw [Int.modEq_iff_dvd, Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hd
  rcases e with _ | a
  · simp
  rw [← Int.natCast_dvd,← Int.modEq_iff_dvd]
  obtain ⟨b,hb⟩ := hd
  have hb₀ : 0 < b := Nat.pos_of_mul_pos_left (hb ▸ hM)
  have hpp : p ∣ M := hb ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) b
  have hpm := Nat.mem_primeFactors.mpr ⟨hp,hpp,hM.ne'⟩
  have hmul : M/p = p^a*b := by
    rw [hb,pow_succ',mul_assoc,Nat.mul_div_cancel_left _ hp.pos]
  have hloc := prime_power_block_power_sum p n a b hp hn (Or.inr he) hb₀
  rw [← hb] at hloc
  have hterm (q : ℕ) (hq : q ∈ T) : ((M/q:ℕ):ℤ) ≡
      (if q=p then ((M/p:ℕ):ℤ) else 0) [ZMOD (p^(a+1):ℕ)] := by
    by_cases hqp : q=p
    · simp [hqp]
    · simp only [ite_eq_right hqp,Int.modEq_zero_iff_dvd]
      have hqM := (mem_filter.mp hq).1
      have hqd := Nat.dvd_of_mem_primeFactors hqM
      have hcop :=
        ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hqM) hp).mpr hqp).pow_right (a+1)
      exact_mod_cast (Nat.dvd_div_iff_mul_dvd hqd).mpr (hcop.mul_dvd_of_dvd_of_dvd hqd ⟨b,hb⟩)
  have H := Int.ModEq.sum hterm
  rw [sum_ite_eq'] at H
  have hmem : p ∈ T ↔ p-1 ∣ n := by simp [T,hpm]
  simp only [hmem,hmul] at H
  push_cast at H
  by_cases h : p - 1 ∣ n <;> simp only [h,ite_true,ite_false] at hloc H <;>
    exact hloc.trans (by simpa [neg_mul] using H.neg.symm)

end MetaMathlibExt
