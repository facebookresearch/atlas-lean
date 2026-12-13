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
# Two sample banks with one adverse hidden copy

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, averaging samplers, Definition 3.29, p. 71. Vadhan defines samplers through averages of
oracle values. The adversarial copy model and its tilt between unequal bank sizes are derived
here.
-/

@[expose] public section
namespace MathlibExt.Probability.SingleCopyMajorityBankDesign
open Finset

/-- **Variance budget for two banks with one possible duplicated draw.**
Both banks are finite. Before copying, observations across and within both banks are
independent, with unit variance and a common expectation. Replacing the observation at a
fixed distinct position by the same draw adds twice the product of the two weights to the
independent variance. Copies are allowed across banks and on specified off-diagonal pairs
in the minor bank, never within the major bank. For `E j j` the extra bound is a formal
constraint, not a self-copy variance.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, averaging samplers, Definition 3.29, p. 71. Vadhan defines averaging samplers through
oracle evaluations. The incomplete graph of possible copy faults and its variance budget are
defined here. -/
def safe {I J : Type*} [Fintype I] [Fintype J] (E : J → J → Prop) (x : I → ℝ) (y : J → ℝ) (t : ℝ) :=
  let V := (∑ i,(x i)^2)+(∑ j,(y j)^2)
  (∀ i j,V+2*x i*y j≤t) ∧ ∀ j k,E j k → V+2*y j*y k≤t

private theorem scatter {I : Type*} [Fintype I] (x : I → ℝ) (m u : ℝ)
    (size : (Fintype.card I : ℝ) = m)
    (sum : (∑ i, x i) = m * u) : (∑ i,(x i)^2)=(∑ i,(x i-u)^2)+m*u^2 := by
  have e := sum_congr (s₁:=(univ : Finset I)) rfl
    (fun i _ ↦ show (x i-u)^2=(x i)^2-2*u*x i+u^2 by ring)
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_univ,
    nsmul_eq_mul,size,sum] at e
  linear_combination -e

/-- **Cross-bank copies determine the unique optimal weights even with extra minor-bank links.**
The larger bank has size $m>1$ and the smaller has size $1\le n\le m$. The optimal
mass per position is $(m-1)/(m(m+n-2))$ on the larger side and the analogous
expression with numerator $n-1$ on the smaller side. Give the attained least
budget and classify every unit-sum nonnegative layout reaching it. In particular
a singleton minor bank receives zero, without assuming identical weights in advance.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, averaging samplers, Definition 3.29, p. 71. Vadhan treats averages from a sample
sequence. The sharp weighting rule for an unknown duplicated sample from these admissible pairs
is derived here. -/
theorem design {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] (E : J → J → Prop)
    (many : 1 < Fintype.card I) (order : Fintype.card J ≤ Fintype.card I) :
    let m : ℝ := Fintype.card I; let n : ℝ := Fintype.card J; let D := m+n-2
    let a := (m-1)/(m*D); let b := (n-1)/(n*D); let T := m*a^2+n*b^2+2*a*b
    let legal := fun (x : I → ℝ) (y : J → ℝ) ↦ (∀ i,0≤x i) ∧ (∀ j,0≤y j) ∧ (∑ i,x i)+(∑ j,y j)=1
    IsLeast {t | ∃ x y,legal x y ∧ safe E x y t} T ∧
      ∀ x y,legal x y → (safe E x y T ↔ (∀ i,x i=a) ∧ ∀ j,y j=b) := by
  classical
  intro m n D a b T legal
  have m1 : 1<m := by dsimp only [m]; exact_mod_cast many
  have n1 : 1≤n := by dsimp only [n]; exact_mod_cast (show 1≤Fintype.card J from Fintype.card_pos)
  have nm : n≤m := by dsimp only [n,m]; exact_mod_cast order
  have pm : 0<m := by linarith
  have pn : 0<n := by linarith
  have pd : 0<D := by dsimp only [D]; linarith
  have ma : m*a=(m-1)/D := by dsimp only [a]; field_simp
  have nb : n*b=(n-1)/D := by dsimp only [b]; field_simp
  have total : m*a+n*b=1 := by rw [ma,nb]; field_simp; dsimp only [D]; ring
  have ba : b≤a := by
    dsimp only [b,a]; apply (div_le_div_iff₀ (mul_pos pn pd) (mul_pos pm pd)).mpr
    nlinarith only [mul_nonneg pd.le (sub_nonneg.mpr nm)]
  have pa : 0≤a := div_nonneg (sub_nonneg.mpr m1.le) (mul_pos pm pd).le
  have pb : 0≤b := div_nonneg (sub_nonneg.mpr n1) (mul_pos pn pd).le
  have tng : (m*a+b)*n=(n*b+a)*m := by dsimp only [a,b]; field_simp; ring
  have valid : legal (fun _ ↦ a) (fun _ ↦ b) := ⟨fun _ ↦ pa,fun _ ↦ pb,by simpa [m,n] using total⟩
  have bound : safe E (fun _ : I ↦ a) (fun _ : J ↦ b) T := by
    dsimp only [safe,T]; simp only [sum_const,card_univ,nsmul_eq_mul]; constructor
    · intros; rfl
    · intros; nlinarith only [mul_nonneg (sub_nonneg.mpr ba) pb]
  have major (x : I → ℝ) (y : J → ℝ) (t : ℝ) (ok : legal x y) (fit : safe E x y t) :
      let u := (∑ i,x i)/m; let v := (∑ j,y j)/n
      T+(∑ i,(x i-u)^2)+(∑ j,(y j-v)^2)+m*D/n*(u-a)^2≤t := by
    intro u v; have sx : (∑ i,x i)=m*u := (mul_div_cancel₀ _ pm.ne').symm
    have sy : (∑ j,y j)=n*v := (mul_div_cancel₀ _ pn.ne').symm
    obtain ⟨i,_,hi⟩ := exists_max_image univ x univ_nonempty
    obtain ⟨j,_,hj⟩ := exists_max_image univ y univ_nonempty
    have X := sum_le_sum (s:=(univ : Finset I)) (fun k _ ↦ hi k (mem_univ k))
    have Y := sum_le_sum (s:=(univ : Finset J)) (fun k _ ↦ hj k (mem_univ k))
    simp only [sum_const,card_univ,nsmul_eq_mul,sx,sy] at X Y
    have xy := mul_le_mul ((mul_le_mul_iff_right₀ pm).mp X) ((mul_le_mul_iff_right₀ pn).mp Y)
      (div_nonneg (sum_nonneg (fun k _ ↦ ok.2.1 k)) pn.le) (ok.1 i)
    have eq : m*u+n*v=1 := by rw [←sx,←sy]; exact ok.2.2
    have line : n*(v-b)= -m*(u-a) := by linear_combination eq-total
    have iden : m*u^2+n*v^2+2*u*v=T+m*D/n*(u-a)^2 := by
      dsimp only [T,D]; field_simp [pn.ne']; linear_combination
        (n*(v+b)-m*(u-a)+2*u)*line+2*(u-a)*tng
    have risk := fit.1 i j
    rw [scatter x m u rfl sx,scatter y n v rfl sy] at risk; linarith only [risk,xy,iden]
  refine ⟨⟨⟨_,_,valid,bound⟩,?_⟩,?_⟩
  · rintro t ⟨x,y,ok,h⟩; have z := major x y t ok h; dsimp only at z
    nlinarith only [z,sum_nonneg (s:=(univ : Finset I)) (fun i _ ↦ sq_nonneg (x i-(∑ i,x i)/m)),
      sum_nonneg (s:=(univ : Finset J)) (fun j _ ↦ sq_nonneg (y j-(∑ j,y j)/n)),
      mul_nonneg (div_pos (mul_pos pm pd) pn).le (sq_nonneg ((∑ i,x i)/m-a))]
  · intro x y ok; constructor
    · intro fit; let u := (∑ i,x i)/m; let v := (∑ j,y j)/n; have z := major _ _ _ ok fit
      change T+(∑ i,(x i-u)^2)+(∑ j,(y j-v)^2)+m*D/n*(u-a)^2≤T at z
      have x0 := sum_nonneg (s:=(univ : Finset I)) (fun i _ ↦ sq_nonneg (x i-u))
      have y0 := sum_nonneg (s:=(univ : Finset J)) (fun j _ ↦ sq_nonneg (y j-v))
      have pD := div_pos (mul_pos pm pd) pn
      have uu : u=a := by
        by_contra ne
        linarith only [z,x0,y0,mul_pos pD (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
      rw [uu,sub_self,zero_pow (by decide : 2≠0),mul_zero,add_zero] at z
      have left i := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (x i-a))).mp
        (by linarith only [z,y0,uu ▸ x0]) i (mem_univ _)
      have right j := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (y j-v))).mp
        (by linarith only [z,uu ▸ x0,y0]) j (mem_univ _)
      have xx i : x i=a := by nlinarith only [left i]
      have vv : v=b := by
        apply mul_left_cancel₀ pn.ne'; have h := ok.2.2
        simp only [xx,sum_const,card_univ,nsmul_eq_mul] at h
        have e : n*v=∑ j,y j := mul_div_cancel₀ _ pn.ne'; linear_combination e+h-total
      exact ⟨xx,fun j ↦ by have e := right j; rw [vv] at e; nlinarith only [e]⟩
    · rintro ⟨xx,yy⟩; have h := funext xx; have g := funext yy; rw [h,g]; exact bound

end MathlibExt.Probability.SingleCopyMajorityBankDesign
