/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace SteinRepetends
/-- The base $10^6$ of the six-digit halves. -/
public def radix : ℕ := 1000000
/-- The number $10^{12}-1$. -/
public def repunit := 10^12-1
/-- `period a d k` holds when $k>0$ and $a(10^k-1)=dc$ for some natural number $c<10^k$, that
is, $c$ is a repeating block of $k$ decimal digits for $a/d$. -/
public def period (a d k : ℕ) : Prop := 0<k ∧ ∃ c:ℕ,c<10^k ∧ a*(10^k-1)=d*c
/-- `least a d` holds when `period a d 12` holds and `period a d k` fails for $0<k<12$. -/
public def least (a d : ℕ) : Prop := period a d 12 ∧ ∀ k:Fin 12,0<k.val → ¬period a d k.val
/-- The twelve-digit block $a(10^{12}-1)/d$, with natural-number division. -/
public def block (a d : ℕ) := a*repunit/d
/-- `midy a d` says that the two six-digit halves of `block a d` sum to $999999$. -/
public def midy (a d : ℕ) := block a d/radix+block a d%radix=radix-1
private lemma periodIff {a d k : ℕ} (hd : a < d) (hk : 0 < k)
    (co : a.Coprime d) : period a d k
    ↔ d∣10^k-1 := by
  constructor
  · rintro ⟨_,c,_,e⟩; exact co.symm.dvd_of_dvd_mul_left ⟨c,e⟩
  · rintro ⟨t,e⟩; refine ⟨hk,a*t,?_,by rw [e]; ring⟩
    have pos : 0<10^k-1 := by have h:=Nat.one_lt_pow (by omega : k≠0) (by decide : 1<10); omega
    have ht : 0<t := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at e; omega
    have := Nat.mul_lt_mul_of_pos_right hd ht; omega
private def exact12 (d : ℕ) := 1 < d ∧ d ∣ repunit ∧ ∀ k:Fin 12,0<k.val → ¬d∣10^k.val-1
private lemma leastIff {a d : ℕ} (ha : 0 < a) (hd : a < d)
    (co : a.Coprime d) : least a d ↔ exact12 d := by
  unfold least exact12 repunit; constructor
  · rintro ⟨z,h⟩
    exact ⟨by omega,(periodIff hd (by decide) co).mp z,fun k hk => mt (periodIff hd hk
      co).mpr (h k hk)⟩
  · rintro ⟨_,z,h⟩
    exact ⟨(periodIff hd (by decide) co).mpr z,fun k hk => mt (periodIff hd hk co).mp
      (h k hk)⟩
private lemma halves {a d : ℕ} (ha : 0 < a) (hd : a < d)
    (co : a.Coprime d) (h : exact12 d) : midy a d ↔
    d∣radix+1 := by
  have B:0<radix := by decide
  have bb:radix-1+1=radix := by decide
  have eq : repunit=(radix-1)*(radix+1) := by decide
  have div : d∣a*repunit := dvd_mul_of_dvd_right h.2.1 a
  have cb : block a d*d=a*repunit := Nat.div_mul_cancel div
  let H:=block a d/radix; let L:=block a d%radix
  have split : radix*H+L=block a d := Nat.div_add_mod ..
  constructor
  · intro hh; change H+L=radix-1 at hh
    have z : (radix-1)*(a*(radix+1))=(radix-1)*(d*(H+1)) := by
      rw [eq] at cb; rw [←split] at cb
      nlinarith only [cb,congrArg (fun t:ℕ => d*t) hh,congrArg (fun t:ℕ => d*H*t) bb]
    exact co.symm.dvd_of_dvd_mul_left ⟨H+1,Nat.eq_of_mul_eq_mul_left (by decide : 0<radix-1) z⟩
  · rintro ⟨t,e⟩; let w:=a*t; have wt : 0<t := by
      by_contra! h
      have z:t=0 := by omega
      rw [z,mul_zero] at e
      omega
    have wp:0<w := Nat.mul_pos ha wt; have ub:w≤radix := by
      have z:=Nat.mul_lt_mul_of_pos_right hd wt; dsimp [w]; omega
    have e' : block a d=w*(radix-1) := by
      apply Nat.eq_of_mul_eq_mul_right (by omega : 0<d); rw [cb,eq,e]; dsimp [w]; ring
    have dec : w*(radix-1)=radix*(w-1)+(radix-w) := by
      have e1:w-1+1=w := by omega
      have e2:radix-w+w=radix := by omega
      nlinarith only [e1,e2,congrArg (fun u:ℕ => radix*u) e1,congrArg (fun u:ℕ => w*u) bb]
    unfold midy
    rw [e',dec,Nat.mul_add_div B,Nat.div_eq_of_lt (by omega : radix-w<radix),
      Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (by omega : radix-w<radix)]; omega
private def factors : List ℕ := [3,3,3,7,11,13,37,101,9901]
private def divis : List ℕ → List ℕ
  | [] => [1]
  | p::l => let a:=divis l; a ++ a.map (p*·)
private lemma allDvd (l : List ℕ)
    (h : ∀ p ∈ l, p.Prime) (d : ℕ) (hd : d ∣ l.prod) : d ∈ divis l := by
  induction l generalizing d with
  | nil => simpa [divis] using Nat.eq_one_of_dvd_one hd
  | cons p l ih =>
    have pr:=h p (by simp); have good (q:ℕ) (hq:q∈l) : q.Prime := h q (by simp [hq])
    rw [List.prod_cons] at hd; rw [divis,List.mem_append]; by_cases dx:p∣d
    · obtain ⟨k,rfl⟩:=dx; right
      exact List.mem_map.mpr ⟨k,ih good _ ((Nat.mul_dvd_mul_iff_left pr.pos).mp hd),rfl⟩
    · left; exact ih good _ ((pr.coprime_iff_not_dvd.mpr dx).symm.dvd_of_dvd_mul_left hd)
/-- The divisors $d>1$ of $10^{12}-1$ that divide neither $10^6-1$ nor $10^4-1$, enumerated
from the prime factorization of $10^{12}-1$. -/
public def denoms := (divis factors).toFinset.filter fun d => decide (1<d ∧ ¬d∣10^6-1 ∧ ¬d∣10^4-1)
private def finiteL := (divis factors).toFinset
private lemma exactIff (d : ℕ) : exact12 d ↔ d ∈ denoms := by
  have fa:factors.prod=repunit := by decide
  have pr:∀ p∈factors,p.Prime := by
    intro p hp
    have e:p=3 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=37 ∨ p=101 ∨ p=9901 := by simpa [factors] using hp
    rcases e with h|h|h|h|h|h|h <;> subst p <;> norm_num
  by_cases h:d∈finiteL
  · exact (by decide +kernel : ∀ d∈finiteL,(1<d ∧ d∣repunit ∧ ∀ j:Fin 12,0<j.val →
    ¬d∣10^j.val-1) ↔ d∈denoms) d h
  · apply iff_of_false
    · intro z; apply h; apply List.mem_toFinset.mpr; apply allDvd _ pr
      rw [fa]; exact z.2.1
    · exact fun z => h (Finset.mem_filter.mp z).1
private lemma comp (d : ℕ)
    (h : d ∈ denoms) : (d ∣ radix + 1 ↔ d = 9901 ∨ d = 1000001) ∧ 707 ≤ d ∧ d ≤ repunit := by
  exact (by decide +kernel : ∀ d∈denoms,(d∣radix+1 ↔ d=9901 ∨ d=1000001) ∧ 707≤d ∧ d≤repunit) d h
private lemma expansion {a d : ℕ} (ha : 0 < a) (hd : a < d) (h : d ∈ denoms) :
    HasSum (fun j:ℕ => (block a d:ℝ)*(10:ℝ)^(-(12*(j+1):ℤ))) ((a:ℝ)/d) := by
  have eb : block a d*d=a*repunit := Nat.div_mul_cancel (dvd_mul_of_dvd_right
    ((exactIff d).mpr h).2.1 a)
  have er : (block a d:ℝ)*d=a*999999999999 := by exact_mod_cast eb
  let r:ℝ:=(10:ℝ)^(-12:ℤ)
  have rr : ‖r‖<1 := by norm_num [r]
  have e:=((hasSum_geometric_of_norm_lt_one rr).mul_left ((block a d:ℝ)*r))
  have ef : (fun j:ℕ => (block a d:ℝ)*r*r^j)=(fun j:ℕ => (block a d:ℝ)*10^(-(12*(j+1):ℤ))) := by
    funext j; rw [mul_assoc,mul_comm r _,←pow_succ,←zpow_natCast,←zpow_mul]
    congr 2
  rw [ef] at e; convert e using 1
  change (a:ℝ)/d=(block a d:ℝ)*r*(1-r)⁻¹
  have dn:(d:ℝ)≠0 := by exact_mod_cast (show d≠0 by omega)
  norm_num [r] at *; field_simp; linarith
end SteinRepetends
open SteinRepetends

/-- **Twelve-digit decimal periods and complementary half-periods.**
Exactly 186 denominators $d>1$ give $1/d$ a least decimal period of 12. They are the
divisors of $10^{12}-1$ greater than one which divide neither $10^4-1$ nor $10^6-1$;
the least is 707 and the greatest is 999999999999. For every reduced $0<a<d$ write
the twelve digits of $a/d$ as two six-digit integers $H,L$, allowing leading zeroes.
For some such numerator, equivalently every such numerator, $H+L=999999$ exactly when
$d=9901$ or $d=1000001$. The classification of all denominators and the converse for the
half-period sum refine the exercise on multiplicative order.

Source: The underlying problem is posed as an exercise in William Stein,
*Elementary Number Theory: Primes, Congruences, and Secrets*, version of January 23, 2017,
[Exercise 5.7, p. 122](https://wstein.org/ent/ent.pdf#page=129). -/
public theorem twelve_digit_decimal_periods_and_complementary_half_periods :
    (∀ a d:ℕ,0<a → a<d → a.Coprime d → (least a d ↔ d∈denoms)) ∧
    denoms.card=186 ∧ 707∈denoms ∧ repunit∈denoms ∧
    (∀ d∈denoms,707≤d ∧ d≤repunit) ∧ (∀ d∈denoms,∀ a:ℕ,0<a → a<d → a.Coprime d →
      HasSum (fun j:ℕ => (block a d:ℝ)*(10:ℝ)^(-(12*(j+1):ℤ))) ((a:ℝ)/d) ∧
      (midy a d ↔ d=9901 ∨ d=1000001)) := by
  refine ⟨fun a d ha hd co => (leastIff ha hd co).trans (exactIff d),by decide +kernel,
    by decide +kernel,by decide +kernel,fun d hd => (comp d hd).2,?_⟩
  intro d h a ha hd co
  exact ⟨expansion ha hd h,(halves ha hd co ((exactIff d).mpr h)).trans (comp d h).1⟩
end MetaMathlibExt
