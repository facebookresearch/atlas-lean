/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace ChebyshevFactorialWeight

open Finset
private def res : Finset ℕ := {1,2,3,4,5,7,8,9,11,13,14,17,19,23,29}
private def weight (x : ℕ) := if x%30 ∈ res then 1 else 0
private lemma table (x : ℕ) : x+x/30=x/2+x/3+x/5+weight x := by
  have finite : ∀ r : Fin 30, r.val=r.val/2+r.val/3+r.val/5+weight r.val := by decide +kernel
  have H := finite ⟨x%30,Nat.mod_lt _ (by decide)⟩
  have W : weight (x%30)=weight x := by simp [weight]
  dsimp only at H; rw [W] at H; omega
private def top (n : ℕ) := n.factorial*(n/30).factorial
private def bot (n : ℕ) := (n/2).factorial*(n/3).factorial*(n/5).factorial
private def quotient (n : ℕ) := top n/bot n
private def exps (n p : ℕ) := Ico 1 (p.log n+1)
private def good (n p : ℕ) := (exps n p).filter fun j => (n/p^j)%30 ∈ res
private lemma den (n) : bot n≠0 := by simp [bot,Nat.factorial_ne_zero]
private lemma num (n) : top n≠0 := by simp [top,Nat.factorial_ne_zero]
private lemma common (n p : ℕ) (hp : p.Prime) {m : ℕ} (hm : m ≤ n) :
    m.factorial.factorization p=∑ j ∈ exps n p,m/p^j := by
  let primeP : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp]
  exact multiplicity_factorial (p:=p) (lt_of_le_of_lt (Nat.log_monotone hm) (Nat.lt_succ_self _))
private lemma swap (n d k : ℕ) : n/d/k=n/k/d := by
  rw [Nat.div_div_eq_div_mul,mul_comm d k,←Nat.div_div_eq_div_mul]
private lemma balance (n p : ℕ) (hp : p.Prime) :
    (top n).factorization p=(bot n).factorization p+(good n p).card := by
  have a := common n p hp (le_refl n)
  have f (k : ℕ) := common n p hp (Nat.div_le_self n k)
  have gc : (good n p).card=∑ j ∈ exps n p,weight (n/p^j) := by
    simp only [good,weight,Finset.card_filter]
  simp only [top,bot,Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
    Nat.factorization_mul (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _),Finsupp.add_apply,a,f,gc,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  rw [swap n 30,swap n 2,swap n 3,swap n 5]; exact table _
private lemma divides (n : ℕ) : bot n∣top n :=
  (Nat.factorization_prime_le_iff_dvd (den n) (num n)).mp
    fun p hp => (balance n p hp) ▸ Nat.le_add_right _ _
private lemma order (n p : ℕ) (hp : p.Prime) :
    (quotient n).factorization p=(good n p).card := by
  rw [quotient,Nat.factorization_div (divides n),Finsupp.tsub_apply,balance n p hp]; omega
private lemma size (n p : ℕ) (hp : p.Prime) :
    p.log n-p.log (n/6)≤(good n p).card ∧ (good n p).card≤p.log n := by
  have sub : Ico (p.log (n/6)+1) (p.log n+1) ⊆ good n p := by
    intro j hj; obtain ⟨lo,hi⟩ := mem_Ico.mp hj
    have posj : 0<j := by omega
    have posn : n≠0 := by rintro rfl; simp at lo hi; omega
    have z : p^j≤n := Nat.pow_le_of_le_log posn (by omega)
    have small := Nat.lt_pow_of_log_lt hp.one_lt (show p.log (n/6)<j by omega)
    have gt : 0<n/p^j := Nat.div_pos z (pow_pos hp.pos _)
    have lt : n/p^j<6 := (Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr (by
      have := (Nat.div_lt_iff_lt_mul (by decide : 0<6)).mp small; simpa only [mul_comm] using this)
    have H : ∀ t : Fin 6,t.val≠0 → t.val%30 ∈ res := by decide +kernel
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨posj,hi⟩,H ⟨_,lt⟩ gt.ne'⟩
  constructor
  · simpa using card_le_card sub
  · simpa [good,exps] using card_le_card (filter_subset (fun j => (n/p^j)%30 ∈ res) (exps n p))
private lemma sand (n : ℕ) : Nat.lcmUpto n/Nat.lcmUpto (n/6)∣quotient n ∧
    quotient n∣Nat.lcmUpto n := by
  have dvd := Nat.lcmUpto_dvd_lcmUpto (Nat.div_le_self n 6)
  have nz : quotient n≠0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (num n)) (divides n))
    (Nat.pos_of_ne_zero (den n))).ne'
  have nl := Nat.lcmUpto_ne_zero n
  have nl' := Nat.lcmUpto_ne_zero (n/6)
  constructor
  · apply (Nat.factorization_prime_le_iff_dvd
      (Nat.div_pos (Nat.le_of_dvd nl.bot_lt dvd) nl'.bot_lt).ne' nz).mp
    intro p hp
    rw [Nat.factorization_div dvd,Finsupp.tsub_apply,Nat.factorization_lcmUpto _ hp,
      Nat.factorization_lcmUpto _ hp,order n p hp]; exact (size n p hp).1
  · apply (Nat.factorization_prime_le_iff_dvd nz nl).mp; intro p hp
    rw [Nat.factorization_lcmUpto _ hp,order n p hp]; exact (size n p hp).2

/-- **The period-thirty factorial sieve and its finite prime-power bounds.**
For any nonnegative integer N, divide N! times ⌊N/30⌋! by the product of ⌊N/2⌋!, ⌊N/3⌋!,
and ⌊N/5⌋!. The quotient is an integer. A prime power pʲ, j positive, contributes one to
its p-adic valuation precisely when ⌊N/pʲ⌋ modulo 30 is one of
1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 14, 17, 19, 23, 29. Writing L(N) for the least common
multiple through N, with L(0)=1, the quotient divides L(N) and is divisible by L(N)/L(⌊N/6⌋).
At N=30 it equals 77636318760; at N=300 it is strictly between 2³⁹³ and 2³⁹⁴.

Source: Noam Elkies, *Čebyšev (and von Mangoldt and Stirling)*, [equation (1), p. 1 and Exercise 2, p. 4](https://people.math.harvard.edu/~elkies/M229.20/chebi.pdf#page=4).
The residue weights and both divisibilities here are finite deductions from the factorial method. -/
public theorem
    _root_.MetaMathlibExt.the_period_thirty_factorial_sieve_and_its_finite_prime_power_bounds :
    let a (n : ℕ) := n.factorial*(n/30).factorial
    let b (n : ℕ) := (n/2).factorial*(n/3).factorial*(n/5).factorial
    let q (n : ℕ) := a n/b n
    (∀ n,b n∣a n) ∧ (∀ n p,p.Prime → (q n).factorization p=
      ((Ico 1 (p.log n+1)).filter fun j => (n/p^j)%30 ∈
        ({1,2,3,4,5,7,8,9,11,13,14,17,19,23,29}:Finset ℕ)).card) ∧
    (∀ n,Nat.lcmUpto n/Nat.lcmUpto (n/6)∣q n ∧ q n∣Nat.lcmUpto n) ∧
    q 30=77636318760 ∧ 2^393<q 300 ∧ q 300<2^394 :=
  ⟨divides,order,sand,by decide +kernel,by decide +kernel,by decide +kernel⟩

end ChebyshevFactorialWeight
end MetaMathlibExt
