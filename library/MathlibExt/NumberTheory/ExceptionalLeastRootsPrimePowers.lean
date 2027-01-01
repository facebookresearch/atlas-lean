/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Multiplicity
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Primality
import Mathlib.Tactic

namespace MetaMathlibExt
namespace ExceptionalGenerators
open Mathlib.Tactic.Primality
/-- The two exceptional primes, in increasing order. -/
@[expose] public def prime (i : Bool) := if i then 6692367337 else 40487
/-- The smallest representative generating the higher levels. -/
@[expose] public def best (i : Bool) := if i then 7 else 10
private def digit (i : Bool) := if i then 3166166055 else 12312
private def firstDigit (i : Bool) := if i then 6389008445 else 14349
private lemma p40487 : Nat.Prime 40487 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 31, 653] }])
private lemma p91127 : Nat.Prime 91127 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 23, 283] }])
private lemma p15491591 : Nat.Prime 15491591 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 17, 91127] }]) [p91127]
private lemma p278848639 : Nat.Prime 278848639 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3,
    15491591] }]) [p15491591]
private lemma p6692367337 : Nat.Prime 6692367337 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3,
    278848639] }]) [p278848639]
private lemma primes (i : Bool) : (prime i).Prime := by
  cases i
  · exact p40487
  · exact p6692367337
private lemma powerOne (a m n : ℕ) (hm : 1 < m) :
    powMod a n m=1 ↔ (a:ZMod m)^n=1 := by
  have e := ZMod.natCast_eq_natCast_iff' (a^n) 1 m
  simpa only [powMod_def,Nat.cast_pow,Nat.cast_one,Nat.mod_eq_of_lt hm] using e.symm
private lemma cert {a p d : ℕ} (hp : 1 < p) (s : List ℕ)
    (fac : s.prod = d) (all : ∀ q ∈ s, q.Prime)
    (ok : powMod a d p = 1 ∧ s.all (fun q => powMod a (d / q) p != 1) = true) :
    orderOf (a:ZMod p)=d := by
  apply orderOf_eq_of_pow_and_pow_div_prime ((powerOne _ _ _ hp).mp ok.1)
  intro q h hd
  obtain ⟨r,hr,dv⟩ := h.prime.dvd_prod_iff.mp (fac.symm ▸ hd)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq h (all r hr)).mp dv
  exact fun e => (bne_iff_ne.mp (List.all_eq_true.mp ok.2 _ hr)) ((powerOne _ _ _ hp).mpr e)
private def factors (i : Bool) : List ℕ := if i then [2,2,2,3,278848639] else [2,31,653]
private lemma primeList : ∀ q ∈ ([2,3,31,653,278848639] : List ℕ), q.Prime := by
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> first | exact p278848639 | norm_num
private lemma first (i : Bool) (a : ℕ) (h : a = 5 ∨ a = best i) : orderOf (a:ZMod
    (prime i))=prime i-1 := by
  apply cert (primes i).one_lt (factors i)
  · cases i <;> decide
  · intro q h; apply primeList q
    exact (by decide +kernel : ∀ i : Bool,∀ q ∈ factors i,
      q ∈ ([2,3,31,653,278848639] : List ℕ)) i q h
  · rcases h with rfl|rfl <;> cases i <;> decide +kernel
private lemma digits (i : Bool) :
    powMod 5 (prime i-1) (prime i^3)=1+prime i^2*digit i ∧
    powMod (best i) (prime i-1) (prime i^2)=1+prime i*firstDigit i := by cases i <;> decide +kernel
private lemma mulOrder {p a d s : ℕ} [hp : Fact p.Prime] (odd : Odd p) (ha : 1 < a)
    (hd : orderOf (a : ZMod p) = d) (dp : 0 < d) (hs : 1 ≤ s)
    (val : multiplicity p (a ^ d - 1) = s) (n : ℕ) (hn : 0 < n) :
    orderOf (a:ZMod (p^n))=d*p^(n-s) := by
  let x := a^d
  have hx : 1<x := Nat.one_lt_pow dp.ne' ha
  have f0 : FiniteMultiplicity p (x-1) := Nat.finiteMultiplicity_iff.mpr ⟨hp.out.ne_one,by omega⟩
  have base : p∣x-1 := by
    have h := (f0.pow_dvd_iff_le_multiplicity (k:=1)).mpr (val.symm ▸ hs); simpa using h
  have no : ¬p∣x := by
    intro h; have u := Nat.dvd_sub h base; have e : x-(x-1)=1 := by omega
    rw [e] at u; exact hp.out.not_dvd_one u
  have form (k : ℕ) (hk : 0<k) : ((a:ZMod (p^n))^(d*k)=1) ↔ p^(n-s)∣k := by
    have f1 : FiniteMultiplicity p (x^k-1) := Nat.finiteMultiplicity_iff.mpr ⟨hp.out.ne_one,
      by have := Nat.one_lt_pow hk.ne' hx; omega⟩
    have fk : FiniteMultiplicity p k := Nat.finiteMultiplicity_iff.mpr ⟨hp.out.ne_one,hk⟩
    have lte := Nat.multiplicity_pow_sub_pow (p:=p) odd hx base no hk.ne'
    simp only [one_pow] at lte
    have iff : ((a:ZMod (p^n))^(d*k)=1) ↔ 1 ≡ a^(d*k) [MOD p^n] := by
      simpa only [Nat.cast_pow,Nat.cast_one,Nat.ModEq.comm] using
        (ZMod.natCast_eq_natCast_iff (a^(d*k)) 1 (p^n))
    rw [iff,Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega : 0<a)),pow_mul]
    change p^n∣x^k-1 ↔ _
    rw [f1.pow_dvd_iff_le_multiplicity,lte,val,fk.pow_dvd_iff_le_multiplicity]; omega
  have N : 0<d*p^(n-s) := Nat.mul_pos dp (pow_pos hp.out.pos _)
  apply (orderOf_eq_iff N).mpr; constructor
  · exact (form _ (pow_pos hp.out.pos _)).mpr dvd_rfl
  · intro j lt pos powj
    have red : (a:ZMod p)^j=1 := by
      have e := congrArg (ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p)) powj
      simpa only [map_pow,map_natCast,map_one] using e
    obtain ⟨k,rfl⟩ := hd ▸ orderOf_dvd_of_pow_eq_one red
    have kpos : 0<k := Nat.pos_of_ne_zero (fun z => by subst k; simp at pos)
    have le := Nat.le_of_dvd kpos ((form k kpos).mp powj)
    exact (Nat.not_le_of_gt lt) (Nat.mul_le_mul_left d le)
private lemma valuation {a p s u : ℕ} (hp : p.Prime) (hu : 0 < u) (small : u < p)
    (eq : a % p ^ (s + 1) = 1 + p ^ s * u) : multiplicity p (a - 1) = s := by
  have pp : 0<p^s := pow_pos hp.pos _
  let k := a/p^(s+1)
  have eqn := Nat.div_add_mod' a (p^(s+1))
  have recn : k*p^(s+1)+(1+p^s*u)=a := by simpa only [k,eq] using eqn
  have t : a=p^s*(k*p+u)+1 := calc
    a = k*p^(s+1)+(1+p^s*u) := recn.symm
    _ = _ := by rw [pow_succ p s]; ring
  have rec' : a-1=p^s*(k*p+u) := by omega
  apply multiplicity_eq_of_dvd_of_not_dvd
  · exact ⟨_,rec'⟩
  · rw [rec',pow_succ,Nat.mul_dvd_mul_iff_left pp]; intro h
    have d : p∣u := (Nat.dvd_add_right (dvd_mul_left p _)).mp h
    exact (Nat.not_le_of_gt small) (Nat.le_of_dvd hu d)
private lemma vals (i : Bool) : multiplicity (prime i) (5^(prime i-1)-1)=2 ∧
    multiplicity (prime i) ((best i)^(prime i-1)-1)=1 := by
  obtain ⟨a,b⟩ := digits i; rw [powMod_def] at a b; constructor
  · exact valuation (primes i) (by cases i <;> decide : 0<digit i) (by cases i <;> decide) a
  · exact valuation (primes i) (by cases i <;> decide : 0<firstDigit i) (by cases i <;>
      decide) (by simpa using b)
private def smallOrd (i : Bool) (a : ℕ) := if a=1 then 1 else if i then (if a=2 ∨
    a=4 then 278848639 else 836545917) else 20243
private lemma smaller (i : Bool) (a : ℕ) (ha : 0 < a) (hb : a < best i) (h5 : a ≠ 5) :
    orderOf (a:ZMod (prime i))=smallOrd i a := by
  let ds (i : Bool) (a : ℕ) : List ℕ := if a=1 then [] else if i then (if a=2 ∨
    a=4 then [278848639] else [3,278848639]) else [31,653]
  apply cert (primes i).one_lt (ds i a)
  · cases i <;> dsimp [best] at hb <;> interval_cases a <;> first | contradiction | decide +kernel
  · intro q h; apply primeList q
    have inc : ∀ j : Bool, ∀ n : Fin 10,∀ q ∈ ds j n,q ∈ ([2,3,31,653,278848639] : List ℕ) := by
      decide +kernel
    exact inc i ⟨a,lt_of_lt_of_le hb (by cases i <;> decide)⟩ q h
  · cases i <;> dsimp [best] at hb <;> interval_cases a <;> first | contradiction | decide +kernel

/-- For m>0, the least positive representative generating the full unit group modulo m. -/
public def Least (a m : ℕ) := 0 < a ∧ orderOf (a : ZMod m) = m.totient ∧
  ∀ b : ℕ,0<b → b<a → orderOf (b:ZMod m)≠m.totient
private lemma laws (i : Bool) (n : ℕ) (hn : 0 < n) :
    orderOf (5:ZMod (prime i^n))=(prime i-1)*prime i^(n-2) ∧
    orderOf ((best i:ℕ):ZMod (prime i^n))=(prime i-1)*prime i^(n-1) := by
  let p := prime i; have hp : Fact p.Prime := ⟨primes i⟩
  have odd : Odd p := by cases i <;> decide
  have dp : 0<p-1 := by have := hp.out.one_lt; omega
  exact ⟨mulOrder (p:=p) odd (by decide : 1<5) (first i _ (Or.inl rfl)) dp (by decide)
    (vals i).1 n hn,
    mulOrder (p:=p) odd (by cases i <;> decide : 1<best i) (first i _ (Or.inr rfl)) dp
      (by decide) (vals i).2 n hn⟩
private lemma leastOne (i : Bool) : Least 5 (prime i) := by
  refine ⟨by decide,?_,?_⟩
  · rw [Nat.totient_prime (primes i)]; exact first i _ (Or.inl rfl)
  · intro a pos lt
    have h : 5≤best i := by cases i <;> decide
    have e := smaller i a pos (lt_of_lt_of_le lt h) (by omega)
    rw [e,Nat.totient_prime (primes i)]; cases i <;> interval_cases a <;> decide +kernel
private lemma leastHigher (i : Bool) (n : ℕ) (hn : 2 ≤ n) : Least (best i) (prime i ^ n) := by
  let p := prime i; have hp : p.Prime := primes i; have pos := hp.one_lt
  have tot : (p^n).totient=(p-1)*p^(n-1) := by rw [Nat.totient_prime_pow hp (by omega),Nat.mul_comm]
  refine ⟨by cases i <;> decide,((laws i n (by omega)).2.trans tot.symm),?_⟩
  intro a apos lt; by_cases v : a=5
  · subst a; change orderOf (5:ZMod (p^n))≠(p^n).totient; rw [(laws i n (by omega)).1,tot]
    exact ne_of_lt (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right pos (by omega)) (by omega))
  · have h := smaller i a apos lt v
    have hsmall : smallOrd i a<p-1 := by
      cases i <;> dsimp [best] at lt <;> interval_cases a <;> decide +kernel
    have totGt : 1<(p^n).totient := by
      rw [tot]; have hbig : 2<p := by cases i <;> decide
      exact lt_of_lt_of_le (by omega : 1<p-1) (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _))
    by_cases one : a=1
    · subst a; simp only [Nat.cast_one,orderOf_one]; exact ne_of_lt totGt
    let d := smallOrd i a; have nn : 0<d := by dsimp [d,smallOrd]; split_ifs <;> decide
    have ax : 1<a := by omega
    have hx : 1<a^d := Nat.one_lt_pow nn.ne' ax
    have hpD : p∣a^d-1 := by
      have pow : (a:ZMod p)^d=1 := by
        change (a:ZMod (prime i))^(smallOrd i a)=1; rw [←h,pow_orderOf_eq_one]
      have me : a^d ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp
        (by simpa only [Nat.cast_pow,Nat.cast_one] using pow)
      exact (Nat.modEq_iff_dvd' hx.le).mp me.symm
    have fm := Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one,show 0<a^d-1 by omega⟩
    have v1 : 1≤multiplicity p (a^d-1) := fm.pow_dvd_iff_le_multiplicity.mp (by simpa using hpD)
    have hpF : Fact p.Prime := ⟨hp⟩; have odd : Odd p := by cases i <;> decide
    have o := mulOrder (p:=p) odd ax h nn v1 rfl n (by omega)
    rw [o,tot]
    exact ne_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos
      (Nat.sub_le_sub_left v1 n))) (Nat.mul_lt_mul_of_pos_right hsmall (pow_pos hp.pos _)))
end ExceptionalGenerators
open ExceptionalGenerators Mathlib.Tactic.Primality

/-- **Least primitive roots in two exceptional prime-power towers.**
For p=40487 and p=6692367337 the least positive primitive root modulo p is 5.
For every n≥2 the least primitive root modulo pⁿ is instead b=10 and b=7, respectively.
Here p−1 is 2·31·653 and 2³·3·278848639, respectively. In the smaller prime field the
orders of 2,3,4,6,7,8,9 are 20243. In the larger the orders of 2,3,4,6 are
278848639,836545917,278848639,836545917. At both primes the base 5 loses a power of p:
5^(p−1)≡1+vp² mod p³ with v=12312 and 3166166055, whereas b^(p−1)≡1+wp mod p² with
w=14349 and 6389008445. For every n≥1 the orders modulo pⁿ of 5 and b are therefore
(p−1)p^max(n−2,0) and (p−1)p^(n−1).

Source: Pieter Moree, *Artin’s primitive root conjecture — a survey*,
[§9.7.27, pp. 49–50](https://arxiv.org/pdf/math/0412262#page=50), reports the two
exceptional primes. The least representatives, congruences and orders here are computed. -/
public theorem least_primitive_roots_in_two_exceptional_prime_power_towers (i : Bool) :
    let p := prime i; let b := best i
    p.Prime ∧ Least 5 p ∧ (∀ n : ℕ,2≤n → Least b (p^n)) ∧
    5^(p-1) % p^3=1+p^2*(if i then 3166166055 else 12312) ∧
    b^(p-1) % p^2=1+p*(if i then 6389008445 else 14349) ∧
    ∀ n : ℕ,0<n → orderOf (5:ZMod (p^n))=(p-1)*p^(n-2) ∧
      orderOf (b:ZMod (p^n))=(p-1)*p^(n-1) := by
  refine ⟨primes i,leastOne i,leastHigher i,?_,?_,laws i⟩ <;> rw [←powMod_def]
  · exact (digits i).1
  · exact (digits i).2
end MetaMathlibExt
