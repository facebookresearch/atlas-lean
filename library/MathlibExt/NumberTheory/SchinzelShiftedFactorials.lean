/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Set.Finite.Basic
import MathlibExt.NumberTheory.WilsonQuotients
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Schinzel's composite shifted factorials

## References

* P. Pollack, [*Not Always Buried Deep*](https://www.pollack-math.net/NABDofficial.pdf),
  Chapter 1, §10, Theorem 1.31 and Lemma 1.32, pp. 31–32.
-/

namespace MetaMathlibExt
open MathlibExt.NumberTheory.WilsonQuotientsWanted

/-- **Wilson reflection for weighted factorial divisibility.** For a prime $p$, $0\le i<p$ and
integer weights $r,s$, one has $p\mid si!+(-1)^{i+1}r$ exactly when $p\mid r(p-1-i)!+s$.

Source: P. Pollack, [*Not Always Buried Deep*](https://www.pollack-math.net/NABDofficial.pdf),
Chapter 1, §10, Lemma 1.32, p. 31; allowing arbitrary integer weights is derived here. -/
public theorem weighted_factorial_reflection {p i : ℕ} (hp : p.Prime) (hi : i < p) (r s : ℤ) :
    (p : ℤ) ∣ s * i.factorial + (-1 : ℤ) ^ (i + 1) * r ↔
      (p : ℤ) ∣ r * (p - 1 - i).factorial + s := by
  let : Fact p.Prime := ⟨hp⟩
  have h := (neg_one_pow_mul_factorial_mul_factorial_modEq_neg_one_iff p i hp.pos hi).2 (Or.inr hp)
  rw [Nat.sub_right_comm p i 1] at h
  have hz := (ZMod.intCast_eq_intCast_iff _ _ p).mpr h
  let u : ZMod p := (-1)^i
  let A : ZMod p := i.factorial
  let B : ZMod p := (p-1-i).factorial
  have hAB : u*(A*B) = -1 := by simpa [u,A,B] using hz
  have hU : u*u=1 := by
    dsimp [u]; rw [← pow_add]; exact (show Even (i+i) from ⟨i,rfl⟩).neg_one_pow
  have hP : A*B = -u := by linear_combination u*hAB - (A*B)*hU
  have hUA : u ≠ 0 := by dsimp [u]; exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hB : B ≠ 0 := by intro hb; rw [hb,mul_zero] at hP; exact hUA (neg_eq_zero.mp hP.symm)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast; rw [pow_succ]
  change (s:ZMod p)*A + u*(-1)*(r:ZMod p) = 0 ↔ (r:ZMod p)*B+s = 0
  have he : ((s:ZMod p)*A+u*(-1)*r)*B = -u*((r:ZMod p)*B+s) := by linear_combination (s:ZMod p)*hP
  constructor
  · intro hh; rw [hh,zero_mul] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (neg_ne_zero.mpr hUA)
  · intro hh; rw [hh,mul_zero] at he; exact (mul_eq_zero.mp he).resolve_right hB

private lemma prime_three {n : ℕ} (h : n % 4 = 3) : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 4 = 3 := by
  induction n using induction_on_primes with
  | zero => simp at h
  | one => simp at h
  | prime_mul p a hp ih =>
    have T : ∀ x y : Fin 4, x.val*y.val % 4 = 3 → x.val=3 ∨ y.val=3 := by decide
    rw [Nat.mul_mod] at h
    rcases T ⟨p%4,by omega⟩ ⟨a%4,by omega⟩ h with h|h
    · exact ⟨p,hp,dvd_mul_right ..,h⟩
    · obtain ⟨q,hq,hd,hres⟩ := ih h; exact ⟨q,hq,hd.mul_left _,hres⟩

private lemma construct {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (N : ℕ) :
    ∃ n C : ℕ, N < n ∧ 1 < C ∧ ¬ C.Prime ∧ s*C = r*n.factorial+s := by
  let B := N+4*s+1
  let i := 4*(4*r*r+r*B.factorial+s+1)
  have hb : 4*r*r ≤ i := by dsimp [i]; omega
  have hB : r*B.factorial+s ≤ i := by dsimp [i]; omega
  have hsp : s ≤ i := by omega
  obtain ⟨u,hu⟩ := Nat.dvd_factorial (by positivity : 0 < 4*r*r) hb
  let y := 4*r*s*u
  have hU : 0 < u := by
    by_contra! hu'; have := Nat.factorial_pos i; simp [show u=0 by omega] at hu; omega
  have hy : 0 < y := by dsimp [y]; positivity
  have hy4 : 4 ∣ y := by exact ⟨r*s*u,by dsimp [y]; ring⟩
  have hry : r ∣ y := ⟨4*s*u,by dsimp [y]; ring⟩
  have hY : r*y = s*i.factorial := by dsimp [y]; rw [hu]; ring
  obtain ⟨p,hp,hpy,hp4⟩ := prime_three (n := y-1) (by omega)
  have hpd : ¬ p ∣ y := by intro h; have := Nat.dvd_sub h hpy
                           have he : y - (y-1)=1 := by omega
                           exact hp.not_dvd_one (he ▸ this)
  have hpr : ¬ p ∣ r := fun h ↦ hpd (h.trans hry)
  have hpi : i < p := by
    by_contra! H
    have hfac := Nat.dvd_factorial hp.pos H
    have hd := hfac.mul_left s; rw [← hY] at hd
    exact (hp.dvd_mul.mp hd).elim hpr hpd
  have hyz : (p:ℤ) ∣ (y:ℤ)-1 := by
    rw [← Nat.cast_one (R := ℤ), ← Nat.cast_sub (by omega : 1 ≤ y)]
    exact Int.natCast_dvd_natCast.mpr hpy
  have hiEven : Even i := ⟨2*(4*r*r+r*B.factorial+s+1),by dsimp [i]; ring⟩
  have hstart : (p:ℤ) ∣ (s:ℤ)*i.factorial+(-1:ℤ)^(i+1)*r := by
    rw [pow_succ,hiEven.neg_one_pow,one_mul,neg_one_mul]
    convert hyz.mul_left (r:ℤ) using 1
    have hz : (r:ℤ)*y=s*i.factorial := by exact_mod_cast hY
    linear_combination -hz
  let n := p-1-i
  have hn : p ∣ r*n.factorial+s := by
    exact_mod_cast (weighted_factorial_reflection hp hpi r s).mp hstart
  have hle := Nat.le_of_dvd (by positivity : 0 < r*n.factorial+s) hn
  have hbn : B < n := by
    by_contra! H; have := Nat.mul_le_mul_left r (Nat.factorial_le H); omega
  obtain ⟨v,hv⟩ := Nat.dvd_factorial (by omega : 0 < 4*s) (by dsimp [B] at hbn; omega : 4*s ≤ n)
  let C := 4*r*v+1
  have he : s*C = r*n.factorial+s := by dsimp [C]; rw [hv]; ring
  have hps : ¬ p ∣ s := by intro hd; have := Nat.le_of_dvd hs hd; omega
  have hpc := (hp.dvd_mul.mp (he ▸ hn : p ∣ s*C)).resolve_left hps
  have hpC : p ≠ C := by intro h; rw [h] at hp4; simp [C,Nat.mul_assoc] at hp4
  have hC : 1 < C := by
    by_contra! h; have hpos : 0 < C := by dsimp [C]; omega
    exact hp.not_dvd_one ((show C=1 by omega) ▸ hpc)
  exact ⟨n,C,by dsimp [B] at hbn; omega,hC,
    fun h ↦ hpC ((Nat.prime_dvd_prime_iff_eq hp h).mp hpc),he⟩

/-- **Schinzel's theorem on composite shifted factorials.** For every positive rational $q$,
infinitely many natural indices $n$ have $q n!+1$ equal to a composite positive integer.

Source: P. Pollack, [*Not Always Buried Deep*](https://www.pollack-math.net/NABDofficial.pdf),
Chapter 1, §10, Theorem 1.31, pp. 31–32 (Schinzel). -/
public theorem schinzel_infinite_composite_shifted_factorials {q : ℚ} (hq : 0 < q) :
    {n : ℕ | ∃ C : ℕ, 1 < C ∧ ¬ C.Prime ∧ q * n.factorial + 1 = C}.Infinite := by
  apply Set.infinite_of_forall_exists_gt; intro N
  have hnum : 0 < q.num := Rat.num_pos.mpr hq
  obtain ⟨n,C,hn,hC,hcomp,he⟩ := construct (by omega : 0 < q.num.toNat) q.den_pos N
  refine ⟨n,⟨C,hC,hcomp,?_⟩,hn⟩
  have hz : (q.den:ℚ)*C = (q.num.toNat:ℚ)*n.factorial+q.den := by exact_mod_cast he
  have hcast : (q.num.toNat:ℚ) = q.num := by exact_mod_cast Int.toNat_of_nonneg hnum.le
  rw [hcast] at hz
  have hden : (q.den:ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  rw [← Rat.num_div_den q]; field_simp; linarith

end MetaMathlibExt
