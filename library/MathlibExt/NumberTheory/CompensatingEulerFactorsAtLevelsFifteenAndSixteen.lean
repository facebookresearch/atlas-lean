/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Prod
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MetaMathlibExt
namespace ClarkEuler
open Finset PowerSeries
public def N (s : Bool) : ℕ := if s then 16 else 15
public noncomputable def f (s : Bool) (p : ℕ) := orderOf (p : ZMod (N s))
public def geometric (d : ℕ) : PowerSeries ℤ := PowerSeries.mk (fun n => if d ∣ n then 1 else 0)
public noncomputable def A (s : Bool) (p e : ℕ) : ℤ :=
  coeff e ((geometric (f s p)) ^ (8 / f s p))
private lemma inverse (d : ℕ) (hd : 0 < d) : (1-X^d) * geometric d = 1 := by
  apply PowerSeries.ext; intro n; rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_one]
  simp only [geometric, coeff_mk]; by_cases h : d ≤ n
  · rw [ite_eq_left h]; have e : d ∣ n-d ↔ d ∣ n := by
      have q := Nat.sub_add_cancel h; constructor
      · intro w; rw [←q]; exact dvd_add w (dvd_refl _)
      · intro w; exact Nat.dvd_sub w (dvd_refl _)
    simp [e, show n ≠ 0 by omega]
  · rw [ite_eq_right h]; by_cases z : n = 0
    · simp [z]
    · have w : ¬d ∣ n := fun dv => h (Nat.le_of_dvd (Nat.pos_of_ne_zero z) dv)
      simp [z,w]
private def conv (d : ℕ) : ℕ → ℕ → ℕ
  | 0,n => if n = 0 then 1 else 0
  | k+1,n => ∑ j ∈ range (n+1), conv d k j * (if d ∣ n-j then 1 else 0)
private lemma eqConv (d k n : ℕ) : coeff n ((geometric d)^k) = (conv d k n : ℤ) := by
  induction k generalizing n with
  | zero => rw [pow_zero,coeff_one]; by_cases z : n = 0 <;> simp [conv,z]
  | succ k ih =>
    rw [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i ((geometric d)^k) * coeff j (geometric d)) n]; unfold conv
    push_cast; apply sum_congr rfl; intro j _; rw [ih]; by_cases w : d ∣ n-j <;> simp [geometric, w]
public def binomCoeff (d n : ℕ) : ℕ :=
  if d ∣ n then Nat.choose (8 / d + n / d - 1) (n / d) else 0
private abbrev T := Fin 7
private def types : T → ℕ × ℕ := ![(1, 2), (1, 4), (2, 2), (2, 4), (4, 1), (4, 2), (4, 4)]
private def kind (p : ℕ) : T := Fin.ofNat _ ((#[0,0,0,0,0,0,0,5,0,0,0,3,0,6,0,0,0,4,0,3,0,0,0,
    5,0,0,0,0,0,3,0,0,0,0,0,0,0,6,0,0,0,2,0,
    6,0,0,0,5,0,0,0,0,0,6,0,0,0,0,0,3,0,1,0,0,0,0,0,6,0,0,0,2,0,5,0,0,0,0,0,2,0,0,0,6,0,0,
    0,0,0,2,0,0,0,0,0,0,0,4,0,0,0,3,0,5,0,0,0,6,0,3,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,
    0,0,3,0,0,0,0,0,5,0,3,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,6,0,0,0,0,0,6,0,0,0,5,0,0,0,0,
    0,6,0,0,0,0,0,3,0,1,0,0,0,0,0,0,0,0,0,2,0,4,0,0,0,6,0,2] : Array ℕ).getD p 0)
private def deg (s : Bool) (j : T) := if s then (types j).2 else (types j).1
public abbrev sample (p : ℕ) := 7 ≤ p ∧ p ≤ 199 ∧ p.Prime
private lemma f_eq (s : Bool) (p : ℕ) (hp : sample p) : f s p = deg s (kind p) := by
  have bd : p < 200 := by have := hp.2.1; omega
  let d := deg s (kind p)
  have H := (by decide +kernel : ∀ (t : Fin 200) (s : Bool), 7 ≤ t.val → t.val.Prime →
      let d := deg s (kind t.val)
      (t.val : ZMod (N s))^d = 1 ∧ d ≠ 0 ∧
      (∀ r ∈ d.primeFactors, (t.val : ZMod (N s))^(d/r) ≠ 1)) ⟨p,bd⟩ s hp.1 hp.2.2
  apply orderOf_eq_of_pow_and_pow_div_prime H.1; intro r prime dv
  exact H.2.2 r (Nat.mem_primeFactors.mpr ⟨prime,dv,H.2.1⟩)
private lemma coef_eq (s : Bool) (p e : ℕ) (h : sample p) (he : e ≤ 8) :
    A s p e = (binomCoeff (deg s (kind p)) e : ℤ) := by
  rw [A, f_eq s p h, eqConv]; congr 1
  exact (by decide +kernel : ∀ (j : T) (s : Bool) (n : Fin 9),
    conv (deg s j) (8/deg s j) n.val = binomCoeff (deg s j) n.val) (kind p) s ⟨e,by omega⟩
public def compensation (p q e h : ℕ) :=
  let a := A false p e; let b := A true p e; let c := A false q h; let d := A true q h
  0 < a*c ∧ a*c = b*d ∧ a ≠ b
private def swap (u v : T) : Bool := decide ((types u).1 = (types v).2 ∧
  (types u).2 = (types v).1 ∧ (types u).1 ≠ (types u).2 ∧ ((types u).1 = 4 ∨ (types u).2 = 4))
private lemma criterion (p q e h : ℕ) (hp : sample p) (hq : sample q) (he : e ∈ Icc 1 8)
    (hh : h ∈ Icc 1 8) : compensation p q e h ↔ swap (kind p) (kind q) ∧ e=h ∧ (e=4 ∨ e=8) := by
  unfold compensation; dsimp only; rw [coef_eq _ _ _ hp (mem_Icc.mp he).2,
    coef_eq _ _ _ hp (mem_Icc.mp he).2, coef_eq _ _ _ hq (mem_Icc.mp hh).2,
    coef_eq _ _ _ hq (mem_Icc.mp hh).2]
  exact (by decide +kernel : ∀ (u v : T) (i j : Fin 9), 0 < i.val → 0 < j.val →
    let a : ℤ := binomCoeff (deg false u) i.val; let b : ℤ := binomCoeff (deg true u) i.val
    let c : ℤ := binomCoeff (deg false v) j.val; let d : ℤ := binomCoeff (deg true v) j.val
    (0 < a*c ∧ a*c=b*d ∧ a≠b) ↔ swap u v ∧ i.val=j.val ∧ (i.val=4 ∨ i.val=8))
    (kind p) (kind q) ⟨e,by have := (mem_Icc.mp he).2; omega⟩
    ⟨h,by have := (mem_Icc.mp hh).2; omega⟩ (mem_Icc.mp he).1 (mem_Icc.mp hh).1
public def primes := (Icc 7 199).filter Nat.Prime
public def pairs := (primes ×ˢ primes).filter (fun z => z.1 < z.2 ∧ swap (kind z.1) (kind z.2))
public def caseset := pairs ×ˢ ({(4,4),(8,8)} : Finset (ℕ × ℕ))
set_option maxRecDepth 8000 in
-- Compute the cardinality of the two-prime subset of the finite product.
private lemma pairCount : pairs.card = 88 := by decide +kernel
private lemma memCases (p q e h : ℕ) : ((p,q),(e,h)) ∈ caseset ↔
    sample p ∧ sample q ∧ p < q ∧ e ∈ Icc 1 8 ∧ h ∈ Icc 1 8 ∧ compensation p q e h := by
  simp only [caseset, pairs, primes, mem_product, mem_filter, mem_Icc, mem_insert, mem_singleton,
    Prod.mk.injEq, sample]
  constructor
  · rintro ⟨⟨⟨⟨⟨pl,pu⟩,pp⟩,⟨⟨ql,qu⟩,qp⟩⟩,lt,sw⟩,exp⟩
    have a : sample p := ⟨pl,pu,pp⟩; have b : sample q := ⟨ql,qu,qp⟩
    rcases exp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      exact ⟨a,b,lt,⟨by decide,by decide⟩,⟨by decide,by decide⟩,
        (criterion _ _ _ _ a b (by decide) (by decide)).mpr ⟨sw,rfl,by decide⟩⟩
  · rintro ⟨a,b,lt,he,hh,hc⟩
    have H := (criterion p q e h a b (mem_Icc.mpr he) (mem_Icc.mpr hh)).mp hc
    refine ⟨⟨⟨⟨⟨a.1,a.2.1⟩,a.2.2⟩,⟨⟨b.1,b.2.1⟩,b.2.2⟩⟩,lt,H.1⟩,?_⟩
    rcases H.2 with ⟨rfl,h4|h8⟩
    · exact Or.inl ⟨h4,h4⟩
    · exact Or.inr ⟨h8,h8⟩
private lemma lowerBound {p q e h : ℕ} (hp : sample p) (hq : sample q) (pq : p < q)
    (eq : e = h) (ex : e = 4 ∨ e = 8) : 35153041 ≤ p^e*q^h := by
  have q11 : 11 ≤ q := by
    by_contra! u; have p7 := hp.1
    exact (by decide : ∀ t : Fin 11, 7 < t.val → ¬t.val.Prime) ⟨q,u⟩ (show 7 < q by omega) hq.2.2
  have B : 77 ≤ p*q := Nat.mul_le_mul hp.1 q11
  rw [←eq, ←mul_pow]
  rcases ex with e4|e8
  · rw [e4]; exact Nat.pow_le_pow_left B 4
  · rw [e8]; exact (by decide : 35153041 ≤ 77^8).trans (Nat.pow_le_pow_left B 8)
private lemma leastArg (p q e h : ℕ) (hp : sample p) (hq : sample q) (pq : p < q)
    (he : e ∈ Icc 1 8) (hh : h ∈ Icc 1 8) (hc : compensation p q e h) :
    35153041 ≤ p^e * q^h := by
  have sw := (criterion p q e h hp hq he hh).mp hc
  exact lowerBound hp hq pq sw.2.1 sw.2.2
end ClarkEuler
open ClarkEuler Finset

set_option maxRecDepth 12000 in
-- The finite product runs over both primes independently up to 199.
set_option maxHeartbeats 1400000 in
-- Use the finite prime-pair census and the lower bound for the least argument.
/-- **Equal coefficients from unequal Euler factors at levels 15 and 16.**
For $N \in \{15, 16\}$ and a prime $p$ coprime to $N$, let $f_N(p)$ be the multiplicative
order of $p$ modulo $N$, and let $a_N(p^e)$ be the coefficient of $T^e$ in
$(\sum_{f_N(p) \mid n} T^n)^{8/f_N(p)}$.
For distinct primes $p,q$ coprime to $N$, the coefficient at $p^e q^h$ at level $N$ is
$a_N(p^e)\,a_N(q^h)$.
For every $d \ge 1$, $(1-T^d)\sum_{d \mid n} T^n = 1$, so the series above is
$(1-T^{f_N(p)})^{-8/f_N(p)}$. For primes $7 \le p \le 199$ and $0 \le e \le 8$, with $f = f_N(p)$,
$a_N(p^e)$ equals $\binom{8/f+e/f-1}{e/f}$ if $f \mid e$ and $0$ otherwise.
For all primes $7 \le p, q \le 199$ and $1 \le e, h \le 8$, the product $a_N(p^e)a_N(q^h)$ is
positive and the same at both levels while $a_{15}(p^e) \ne a_{16}(p^e)$ exactly when
$f_{15}(p) = f_{16}(q)$, $f_{16}(p) = f_{15}(q)$, $f_{15}(p) \ne f_{16}(p)$, one of $f_{15}(p)$,
$f_{16}(p)$ is 4, and $e = h = 4$ or $e = h = 8$. With $p < q$ in addition, there are 176 such
choices $(p, q, e, h)$, on 88 pairs of primes, and $p^e q^h \ge 7^4 11^4 = 35153041$, attained
at $p = 7$, $q = 11$, $e = h = 4$, where the coefficient at level 15 is 20.

Source: the statement is derived here. The series $(1-T^{f_N(p)})^{-8/f_N(p)}$ are credited as
the Euler factors at levels 15 and 16 to Pete L. Clark,
*Number Theory: A Contemporary Introduction* (2018), Chapter 17, §3,
[Proposition 17.4](http://alpha.math.uga.edu/~pete/4400FULL2018.pdf#page=219),
pp. 219–220 (not read; unverified). -/
public theorem equal_coefficients_from_unequal_euler_factors_at_levels_15_and_16 :
    (∀ d : ℕ, 0 < d → (1-PowerSeries.X^d) * geometric d = 1) ∧
    (∀ (s : Bool) (p e : ℕ), sample p → e ≤ 8 → A s p e = (binomCoeff (f s p) e : ℤ)) ∧
    (∀ p q e h : ℕ, sample p → sample q → e ∈ Icc 1 8 → h ∈ Icc 1 8 →
      (compensation p q e h ↔ f false p = f true q ∧ f true p = f false q ∧
        f false p ≠ f true p ∧ (f false p = 4 ∨ f true p = 4) ∧ e=h ∧ (e=4 ∨ e=8))) ∧
    (∀ p q e h : ℕ, ((p,q),(e,h)) ∈ caseset ↔ sample p ∧ sample q ∧ p < q ∧
      e ∈ Icc 1 8 ∧ h ∈ Icc 1 8 ∧ compensation p q e h) ∧
    pairs.card = 88 ∧ caseset.card = 176 ∧ ((7,11),(4,4)) ∈ caseset ∧
    A false 7 4 * A false 11 4 = 20 ∧
    ∀ p q e h : ℕ, sample p → sample q → p < q → e ∈ Icc 1 8 → h ∈ Icc 1 8 →
      compensation p q e h → 35153041 ≤ p^e * q^h := by
  refine ⟨inverse, ?_, ?_, memCases, pairCount, ?_, by decide +kernel, ?_, ?_⟩
  · intro s p e hp he; rw [coef_eq _ _ _ hp he, f_eq _ _ hp]
  · intro p q e h a b he hh; rw [criterion p q e h a b he hh]
    simp only [f_eq _ _ a, f_eq _ _ b, swap, decide_eq_true_eq, deg, Bool.false_eq_true,
      ite_false, ite_true]; tauto
  · rw [caseset, card_product,pairCount]; decide +kernel
  · rw [coef_eq false 7 4 (by decide) (by decide), coef_eq false 11 4 (by decide) (by decide)]
    decide +kernel
  · exact leastArg
end MetaMathlibExt
