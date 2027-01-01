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
# Shortest exact random clock for two negative modes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2–2.4.3, pp. 36–40. Vadhan describes the spectral action of a walk. The optimized finite law
on observation gaps cancels two prescribed modes.
-/

@[expose] public section
namespace MathlibExt.Probability.LeastTwoRateDecorrelatingGap
open Finset

/-- **Residual delay charge for cancelling two negative decay rates.**
At integer gap $n$, subtract two mode-dependent credits from the delay itself.
The rates are $-a,-b$ with $0<a<b<1$. The credit weights are chosen for a
clock whose two signed average decays vanish. At times zero, one and two
the residual charge is zero. It is in units of time, not squared error.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2–2.4.3, pp. 36–40. Vadhan uses walk eigenvalues to track decay under iteration. The
two-mode random delay objective and the residual charge are defined here. -/
noncomputable def charge (a b : ℝ) (n : ℕ) :=
  (n:ℝ) - (1+b)/((b-a)*(1+a))*(1-(-a)^n) + (1+a)/((b-a)*(1+b))*(1-(-b)^n)

private theorem tail (a b : ℝ) (ha : 0 < a) (ab : a < b) (hb : b < 1) :
    ∀ n : ℕ,0≤charge a b n ∧ (charge a b n=0 ↔ n≤2) := by
  have pb := ha.trans ab; have oneA : 1+a≠0 := by linarith
  have oneB : 1+b≠0 := by linarith
  have diff := (sub_pos.mpr ab).ne'
  let F := fun n : ℕ ↦ (n:ℝ)-(1-(-b)^n)/(1+b)
  have step n : F (n+1)-F n=1-(-b)^n := by dsimp [F]; push_cast; rw [pow_succ]; field_simp; ring
  have mono : Monotone F := by
    apply monotone_nat_of_le_succ; intro n; have e := step n
    have h : |(-b)^n|≤1 := by rw [abs_pow,abs_neg,abs_of_pos pb]; exact pow_le_one₀ pb.le hb.le
    linarith only [e,(abs_le.mp h).2]
  have first : F 0=0 := by simp [F]
  have growth n (hn : 0<n) : F n<F (n+1) := by
    have h : |(-b)^n|<1 := by rw [abs_pow,abs_neg,abs_of_pos pb]; exact pow_lt_one₀ pb.le hb hn.ne'
    linarith only [step n,(abs_lt.mp h).2]
  have recur (n : ℕ) : charge a b (n+1)+a*charge a b n=(1+a)*F n := by
    dsimp [charge,F]; push_cast; rw [pow_succ,pow_succ]; field_simp [diff,oneA,oneB]; ring
  have non : ∀ n : ℕ,0≤charge a b n := by
    intro n; induction n using Nat.twoStepInduction with
    | zero => simp [charge]
    | one =>
      have e := recur 0; rw [show charge a b 0=0 by simp [charge],first] at e; linarith only [e]
    | more n ih _ =>
      have f := mono (Nat.zero_le n); rw [first] at f
      have e := recur n; have g := recur (n+1)
      have up : F n≤F (n+1) := mono (Nat.le_succ n)
      have low : a*F n≤F n := mul_le_of_le_one_left f (by linarith)
      have gap := sub_nonneg.mpr (low.trans up)
      have gp := mul_nonneg (show 0≤1+a by linarith) gap
      nlinarith only [g,congrArg (a*·) e,mul_nonneg (sq_nonneg a) ih,gp]
  intro n; refine ⟨non n,⟨?_,?_⟩⟩
  · intro eq; by_contra! large; obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le large
    have e := recur (k+1); have f := recur (k+2); have gt := growth (k+1) (by omega)
    have base := mono (Nat.zero_le (k+1)); rw [first] at base
    have gap : 0<F (k+2)-a*F (k+1) := by
      nlinarith only [gt,mul_nonneg (show 0≤1-a by linarith) base]
    rw [show 3+k=k+3 by omega] at eq
    have gp := mul_pos (show 0<1+a by linarith) gap
    nlinarith only [eq,f,congrArg (a*·) e,mul_nonneg (sq_nonneg a) (non (k+1)),gp]
  · intro hn; interval_cases n <;> norm_num [charge] <;> field_simp [diff,oneA,oneB] <;> ring

/-- **The fastest gap law cancelling both modes is unique, even against unbounded menus.**
For any positive $a<b<1$, use a finite set of tickets with nonnegative real
masses summing to one and arbitrary nonnegative integer gaps. If both signed
mode averages vanish, the mean gap exceeds or equals $1/(1+a)+1/(1+b)$.
The excess equals the weighted residual charges, strictly positive for every
used gap above two. Equality pins the three gap masses to $ab,a+b,1$ divided
by $(1+a)(1+b)$. Conversely those three masses cancel the modes and attain
the lower bound. Zero-mass tickets may sit at any gap.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2–2.4.3, pp. 36–40. Vadhan describes propagation of spectral modes by a walk. The minimum
expected delay subject to two exact cancellations is proved here. -/
theorem fastest {I : Type*} [Fintype I] (a b : ℝ) (ha : 0 < a) (ab : a < b) (hb : b < 1)
    (p : I → ℝ) (n : I → ℕ) (nn : ∀ i, 0 ≤ p i) (one : ∑ i, p i = 1)
    (za : (∑ i, p i * (-a) ^ (n i)) = 0) (zb : (∑ i, p i * (-b) ^ (n i)) = 0) :
    let D := (1+a)*(1+b); let L := 1/(1+a)+1/(1+b); let E := ∑ i,p i*(n i:ℝ)
    let m := fun k : ℕ ↦ ∑ i,if n i=k then p i else 0
    E-L=(∑ i,p i*charge a b (n i)) ∧ L≤E ∧
      (E=L ↔ ∀ i,0<p i → n i≤2) ∧ (E=L → (m 0,m 1,m 2)=(a*b/D,(a+b)/D,1/D)) ∧
      (a*b/D+(a+b)/D+1/D=1 ∧ a*b/D+(a+b)/D*(-a)+1/D*(-a)^2=0 ∧
        a*b/D+(a+b)/D*(-b)+1/D*(-b)^2=0 ∧ (a+b)/D+2/D=L) := by
  classical
  intro D L E m; have pb := ha.trans ab; have na : 1+a≠0 := by linarith
  have nb : 1+b≠0 := by linarith
  have diff := (sub_pos.mpr ab).ne'; have nd : D≠0 := mul_ne_zero na nb
  let A := (1+b)/((b-a)*(1+a)); let B := (1+a)/((b-a)*(1+b))
  have coeff : A-B=L := by dsimp [A,B,L]; field_simp [diff,na,nb]; ring
  have terms i : p i*charge a b (n i)=p i*(n i:ℝ)-A*(p i-p i*(-a)^n i)+B*(p i-p i*(-b)^n i) := by
    dsimp [A,B,charge]; ring
  have id : E-L=∑ i,p i*charge a b (n i) := by
    simp only [terms,sum_add_distrib,sum_sub_distrib,←mul_sum,
      sum_sub_distrib,one,za,zb,sub_zero,mul_one]
    dsimp only [E]; linarith only [coeff]
  have non i := mul_nonneg (nn i) (tail a b ha ab hb (n i)).1
  have eq : E=L ↔ ∀ i,0<p i → n i≤2 := by
    rw [←sub_eq_zero,id,sum_eq_zero_iff_of_nonneg (fun i _ ↦ non i)]
    simp only [mem_univ,true_implies]
    constructor
    · intro h i pi; exact (tail a b ha ab hb _).2.mp ((mul_eq_zero.mp (h i)).resolve_left pi.ne')
    · intro h i; by_cases z : p i=0
      · exact mul_eq_zero_of_left z _
      · rw [(tail a b ha ab hb _).2.mpr (h i (lt_of_le_of_ne (nn i) (Ne.symm z))),mul_zero]
  refine ⟨id,by linarith only [id,sum_nonneg (s:=univ) (fun i _ ↦ non i)],eq,?_,?_⟩
  · intro optimal; have supp := eq.mp optimal
    have split (r : ℝ) : (∑ i,p i*r^(n i))=m 0+m 1*r+m 2*r^2 := by
      simp only [m,sum_mul,←sum_add_distrib]; apply sum_congr rfl; intro i _
      by_cases z : p i=0
      · simp [z]
      · have lim := supp i (lt_of_le_of_ne (nn i) (Ne.symm z))
        interval_cases n i <;> norm_num
    have mass : 1=m 0+m 1+m 2 := by simpa only [one_pow,mul_one,one] using split 1
    have x := split (-a); have y := split (-b); rw [za] at x; rw [zb] at y
    have slope : m 1=(a+b)*m 2 := by
      apply mul_left_cancel₀ diff; linear_combination y-x
    have origin : m 0=a*b*m 2 := by rw [slope] at x; linear_combination -x
    have md : D*m 2=1 := by dsimp only [D]; rw [slope,origin] at mass; linear_combination -mass
    have m2 : m 2=1/D := (eq_div_iff nd).mpr (by linear_combination md)
    have m1 : m 1=(a+b)/D := by rw [slope,m2]; ring
    have m0 : m 0=a*b/D := by rw [origin,m2]; ring
    rw [m0,m1,m2]
  · dsimp [D,L]; refine ⟨?_,?_,?_,?_⟩ <;> field_simp [na,nb] <;> ring

end MathlibExt.Probability.LeastTwoRateDecorrelatingGap
