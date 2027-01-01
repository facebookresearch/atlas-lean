/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Conditional histograms of labeled repeated observations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, independent collisions, p. 180. Vadhan studies coincidence between independent draws. The
visibility gate and the three independent cohort normalizations are additional features here.
-/

@[expose] public section
namespace MathlibExt.Probability.SharedLabelShutterRepeatStrata
open Finset

/-- **Visibility-weighted mass of an equal-label coincidence.** Write $v$ for
inverse sensitivity. The raw single-label mass at panel size $n+1$ is the
$(n+1)$st power of the single-read visible mass $p/v$, times $1-c+c v^n$.
With probability $c$ the common label uses one shutter for all its copies;
otherwise each copy has its own shutter. In either branch the labels are iid
with the same law $p$; conditional on all copies having this label, each
shutter opens with probability $1/v$, independently in the private branch.
Each panel size is normalized on its own.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, independent collisions, p. 180. Vadhan compares independent draws through collisions. This
extension gives visibility its own shared or independent state. -/
noncomputable def mass (p v c : ℝ) (n : ℕ) := (p/v)^(n+1)*(1-c+c*v^n)

private theorem quad (x y z a b c : ℝ) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : a * x ^ 2 + b * x + c = 0) (hy : a * y ^ 2 + b * y + c = 0) (hz : a * z ^ 2 + b * z +
        c = 0) :
    a=0 ∧ b=0 ∧ c=0 := by
  have line (p q : ℝ) (ne : p≠q) (h : a*p^2+b*p+c=0) (k : a*q^2+b*q+c=0) :
      a*(p+q)+b=0 := by apply mul_left_cancel₀ (sub_ne_zero.mpr ne); linear_combination h-k
  have l := line x y xy hx hy; have m := line x z xz hx hz
  have zero : a=0 := by apply mul_right_cancel₀ (sub_ne_zero.mpr yz); linear_combination l-m
  have zb : b=0 := by simpa [zero] using l
  exact ⟨zero,zb,by simpa [zero,zb] using hx⟩

/-- **Three different sensitivities separate a common shutter from private detection.**
On a finite label set both positive source laws sum to one. Every inverse
sensitivity is at least one, each sharing probability is strictly between
zero and one, and three named reference inverse sensitivities are pairwise
different. Matching the three raw histograms up to a separate positive common
factor at sizes one, two and three then fixes both the source law and every
sensitivity as well as the sharing probability. Two labels of unequal
sensitivity suffice for a counterexample, with distinct interior sharing
rates and both label laws positive and nonconstant.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, independent collisions, p. 180. Vadhan uses independent sample coincidence as a source
statistic. Here no retained fractions and no shutter outcomes are reported. -/
theorem recover {I : Type*} [Fintype I] (i j k : I) (p P v V : I → ℝ) (c C : ℝ)
    (live : ∀ i, 0 < p i ∧ 0 < P i ∧ 1 ≤ v i ∧ 1 ≤ V i)
    (norm : (∑ i, p i) = 1 ∧ (∑ i, P i) = 1) (mix : c ∈ Set.Ioo (0 : ℝ) 1 ∧ C ∈ Set.Ioo (0 : ℝ) 1)
    (distinct : v i ≠ v j ∧ v i ≠ v k ∧ v j ≠ v k) :
    ( (∀ n≤2,∃ t>0,∀ a,mass (P a) (V a) C n=t*mass (p a) (v a) c n) ↔
      c=C ∧ v=V ∧ p=P) ∧
    (let r := fun b : Bool ↦ if b then (3/8:ℝ) else 5/8
     let R := fun b : Bool ↦ if b then (247/656:ℝ) else 409/656
     let u := fun b : Bool ↦ if b then (3:ℝ) else 5
     let U := fun b : Bool ↦ if b then (2717/773:ℝ) else 4499/773
     ∀ n≤2,∃ t>0,∀ b,mass (R b) (U b) (773/1620) n=t*mass (r b) (u b) (1/2) n) := by
  constructor
  · constructor
    · intro obs; obtain ⟨s,ps,one⟩ := obs 0 (by decide); obtain ⟨b,pb,two⟩ := obs 1 (by decide)
      obtain ⟨d,pd,three⟩ := obs 2 (by decide)
      simp only [mass,pow_zero,zero_add,pow_one,mul_one,sub_add_cancel,mul_one] at one
      let x := fun a ↦ 1-c+c*v a; let X := fun a ↦ 1-C+C*V a
      let m := b/s^2; let D := d/s^3; let A := 1-c; let B := 1-C
      have scale a : X a=m*x a := by
        have h := two a
        simp only [mass,pow_one] at h
        change (P a/V a)^2*X a=b*((p a/v a)^2*x a) at h
        rw [one,mul_pow] at h; dsimp only [m]; field_simp [ps.ne']
        apply mul_right_cancel₀ (pow_ne_zero 2 (div_ne_zero (live a).1.ne' (by linarith [(live
            a).2.2.1] : v a≠0)))
        linear_combination h
      have par a : 1-C+C*(V a)^2=D*(1-c+c*(v a)^2) := by
        have h := three a; change (P a/V a)^3*(1-C+C*(V a)^2)=d*((p a/v a)^3*(1-c+c*(v a)^2)) at h
        rw [one,mul_pow] at h; dsimp only [D]; field_simp [ps.ne']
        apply mul_right_cancel₀ (pow_ne_zero 3 (div_ne_zero (live a).1.ne' (by linarith [(live
            a).2.2.1] : v a≠0)))
        linear_combination h
      let K := C*D/c
      have key a : (m^2-K)*(x a)^2+(-2*B*m+2*K*A)*x a+(B-K*A)=0 := by
        have ident (t u : ℝ) : (1-t+t*u)^2-2*(1-t)*(1-t+t*u)+(1-t)=t*(1-t+t*u^2) := by ring
        have l := ident C (V a); change (X a)^2-2*B*X a+B=_ at l; rw [scale,par] at l
        have r := ident c (v a); change (x a)^2-2*A*x a+A=_ at r
        have kc : K*c=C*D := div_mul_cancel₀ _ mix.1.1.ne'
        linear_combination l-K*r-(1-c+c*(v a)^2)*kc
      have neq a b (h : v a≠v b) : x a≠x b := by
        dsimp [x]
        intro e
        exact h (mul_left_cancel₀ mix.1.1.ne' (add_left_cancel e))
      obtain ⟨l,q,u⟩ := quad _ _ _ _ _ _ (neq i j distinct.1) (neq i k distinct.2.1) (neq j k
          distinct.2.2) (key i) (key j) (key k)
      have positive : 0<B := sub_pos.mpr mix.2.2
      have mm : m=1 := by apply mul_left_cancel₀ positive.ne'; linear_combination -q/2-u
      have kk : K=1 := by rw [mm] at l; linarith only [l]
      have cc : c=C := by dsimp only [A,B] at u; rw [kk] at u; linarith only [u]
      subst C; have vv : v=V := funext fun a ↦ by
        have h := scale a; rw [mm,one_mul] at h; dsimp only [x,X] at h
        exact mul_left_cancel₀ mix.1.1.ne' (add_left_cancel h.symm)
      subst V
      have src a : P a=s*p a := by
        have e := one a; field_simp [show v a≠0 by linarith [(live a).2.2.1]] at e; exact e
      have total := sum_congr (s₁:=univ) rfl (fun a _ ↦ src a)
      rw [←mul_sum,norm.1,norm.2,mul_one] at total
      exact ⟨rfl,rfl,funext fun a ↦ by simpa [←total] using (src a).symm⟩
    · rintro ⟨rfl,rfl,rfl⟩ n _; exact ⟨1,by norm_num,fun _ ↦ (one_mul _).symm⟩
  · intro r R u U n h
    refine ⟨mass (R true) (U true) (773/1620) n / mass (r true) (u true) (1/2) n,?_,?_⟩
    all_goals interval_cases n
    all_goals norm_num [mass,r,R,u,U]

end MathlibExt.Probability.SharedLabelShutterRepeatStrata
