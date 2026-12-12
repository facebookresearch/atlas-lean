/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Overlapping reflection products on evaluation windows

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.4, Construction 5.23, p. 148. Vadhan groups symbols indexed by multiplicative evaluation
sites. The positive reflection-product observations and their two-gain ambiguity are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.OffsetReflectionProductWords
open Finset

/-- **Two partner-product scans with gains on overlapping exponent windows.**
Use consecutive exponents $0,\ldots,n$ of a multiplicative evaluation progression.
The first scanner reflects about the middle of the full interval. The second reflects
on $1,\ldots,n$ only. Here its coordinate $i$ denotes the first exponent minus one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.4, Construction 5.23, p. 148. Vadhan orders evaluation sites multiplicatively. The two
positive partner-product scanners are defined here. -/
def scans (n : ℕ) (p : ℕ → ℝ) (a b : ℝ) (i : ℕ) :=
  (a*p i*p (n-i),b*p (i+1)*p (n-i))

/-- **The entire ambiguity of two offset reflection scans is a geometric tilt.**
Let the last exponent be positive and all compared symbols and both scanner gains
be positive. Use the full-window scan through $n$ and the shifted one only below
$n$. Equalities hold exactly for one common scale times one exponential tilt, with
forced gain compensation in each window. If both words also share their first symbol
and total sum, all symbols and both gains agree. Values past the window are irrelevant.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.4, Construction 5.23, p. 148. Vadhan uses geometrically indexed evaluation blocks. The exact
freedom of two offset products and the mass-and-anchor calibration are established here. -/
theorem fibers (n : ℕ) (p q : ℕ → ℝ) (a b A B : ℝ) (size : 0 < n)
    (pos : ∀ i ≤ n, 0 < p i ∧ 0 < q i) (gain : 0 < a ∧ 0 < b ∧ 0 < A ∧ 0 < B) :
    let obs := (∀ i≤n,(scans n p a b i).1=(scans n q A B i).1) ∧
      ∀ i<n,(scans n p a b i).2=(scans n q A B i).2
    let tilt := ∃ c>0,∃ t>0,(∀ i≤n,q i=c*t^i*p i) ∧ A*c^2*t^n=a ∧ B*c^2*t^(n+1)=b
    (obs ↔ tilt) ∧ ((obs ∧ q 0=p 0 ∧ (∑ i∈range (n+1),q i)=∑ i∈range (n+1),p i) ↔
      a=A ∧ b=B ∧ ∀ i≤n,p i=q i) := by
  intro obs tilt; obtain ⟨pa,pb,pA,pB⟩ := gain
  have inverse (h : obs) : tilt := by
    let c := q 0/p 0; let t := b*A/(a*B)
    have pc : 0<c := div_pos (pos 0 size.le).2 (pos 0 size.le).1
    have pt : 0<t := by dsimp [t]; positivity
    have path i (hi : i≤n) : q i=c*t^i*p i := by
      induction i with
      | zero => dsimp only [c]; field_simp [(pos 0 size.le).1.ne']
      | succ i ih =>
        have e := h.1 i (by omega); have f := h.2 i (by omega); dsimp [scans] at e f
        have step : q (i+1)*p i=t*q i*p (i+1) := by
          dsimp only [t]; field_simp
          apply mul_right_cancel₀ (pos (n-i) (by omega)).2.ne'
          linear_combination b*p (i+1)*e-a*p i*f
        rw [ih (by omega)] at step; rw [pow_succ]; apply mul_right_cancel₀ (pos i (by omega)).1.ne'
        linear_combination step
    refine ⟨c,pc,t,pt,path,?_,?_⟩
    · have e := h.1 0 size.le; dsimp [scans] at e
      rw [path 0 size.le,path n le_rfl] at e; apply mul_right_cancel₀
        (mul_ne_zero (pos 0 size.le).1.ne' (pos n le_rfl).1.ne'); linear_combination -e
    · have e := h.2 0 size; dsimp [scans] at e
      rw [path 1 size,path n le_rfl] at e; rw [pow_succ]; apply mul_right_cancel₀
        (mul_ne_zero (pos 1 size).1.ne' (pos n le_rfl).1.ne'); linear_combination -e
  have forward (h : tilt) : obs := by
    obtain ⟨c,_,t,_,word,u,v⟩ := h
    have pair i j (hi : i≤n) (hj : j≤n) : q i*q j=c^2*t^(i+j)*(p i*p j) := by
      rw [word i hi,word j hj,pow_add]; ring
    constructor
    · intro i hi; dsimp [scans]; rw [mul_assoc A,pair _ _ hi (by omega),show i+(n-i)=n by omega]
      linear_combination -(p i*p (n-i))*u
    · intro i hi; dsimp [scans]
      rw [mul_assoc B,pair _ _ hi (by omega),show i+1+(n-i)=n+1 by omega]
      linear_combination -(p (i+1)*p (n-i))*v
  refine ⟨⟨inverse,forward⟩,⟨?_,?_⟩⟩
  · rintro ⟨h,z,total⟩; obtain ⟨c,pc,t,pt,word,u,v⟩ := inverse h
    have oo := word 0 size.le; rw [z,pow_zero,mul_one] at oo
    have c1 : c=1 := mul_right_cancel₀ (pos 0 size.le).1.ne' (by simpa using oo.symm)
    subst c; simp only [one_mul] at word
    have greater (p q : ℕ → ℝ) (t : ℝ) (big : 1<t) (pp : ∀ i≤n,0<p i)
        (eq : ∀ i≤n,q i=t^i*p i) : (∑ i∈range (n+1),p i)<∑ i∈range (n+1),q i := by
      apply sum_lt_sum
      · intro i hi; have le : i≤n := by simpa using hi
        rw [eq i le]; exact le_mul_of_one_le_left (pp i le).le (one_le_pow₀ big.le)
      · refine ⟨1,by simp [size],?_⟩; rw [eq 1 size,pow_one]
        nlinarith only [mul_pos (sub_pos.mpr big) (pp 1 size)]
    have t1 : t=1 := by
      rcases lt_trichotomy t 1 with h|h|h
      · have bad := greater q p t⁻¹ (by simpa using (one_lt_inv₀ pt).mpr h)
          (fun i hi ↦ (pos i hi).2)
          (fun i hi ↦ by rw [word i hi,inv_pow]; field_simp)
        linarith only [bad,total]
      · exact h
      · have bad := greater p q t h (fun i hi ↦ (pos i hi).1) word; linarith only [bad,total]
    subst t; simp only [one_pow,mul_one,one_mul] at u v word
    exact ⟨u.symm,v.symm,fun i hi ↦ (word i hi).symm⟩
  · rintro ⟨rfl,rfl,e⟩; refine ⟨forward ⟨1,by norm_num,1,by norm_num,?_,by simp,by simp⟩,
      (e 0 size.le).symm,sum_congr rfl (fun i hi ↦ (e i (by simpa using hi)).symm)⟩
    intro i hi; simp [e i hi]

end MathlibExt.InformationTheory.OffsetReflectionProductWords
