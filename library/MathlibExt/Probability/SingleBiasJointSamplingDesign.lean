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
# Joint sampling and averaging under one biased channel

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan defines an averaging sampler. Jointly purchasing precision
and choosing weights against a single bounded bias is a separate design problem.
-/

@[expose] public section
namespace MathlibExt.Probability.SingleBiasJointSamplingDesign
open Finset

/-- **Mean-square bill for one designated faulty sampling channel.** On a finite
set of channels the averaging weights $w$ and sample fractions $z$ each sum to
one. A channel of noise scale $a_j$ contributes $(a_j w_j)^2/z_j$; zero sample
fraction is allowed only with zero weight. Channel $i$ alone may also have bias
of either sign bounded by $1/b_i$. Positive $b_i$ are inverse bias caps.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan defines an averaging sampler. Independent sampling noise
with one adversarial channel bias is a different model, defined here. -/
noncomputable def bill {I : Type*} [Fintype I] (a b w z : I → ℝ) (i : I) :=
  (∑ j,(a j*w j)^2/z j)+(w i/b i)^2

/-- **A strict price cut gives the unique joint allocation and a worst fault lottery.**
There are finitely many channels, with positive noise scales and positive inverse
bias caps. For a nonempty candidate tier $J$, let $B$ sum its inverse caps and
$A$ sum those caps times the noise scales. Assume each scale in the tier is
strictly below $(A+1/A)/B$ and every scale outside is strictly above. Give
only the tier weight, proportional to inverse bias cap, and split observations
in proportion to weight times noise scale. No other legal pair of allocations
meets its worst-case bill. The displayed normalized fault weights certify the
lower bound even when the adversary randomizes before learning the allocation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan studies sampler averages. This joint design and its
certifying distribution for a single faulty channel are proved here. -/
theorem optimal {I : Type*} [Fintype I] [DecidableEq I] (a b : I → ℝ) (J : Finset I)
    (nonempty : J.Nonempty) (pos : ∀ i, 0 < a i ∧ 0 < b i) :
    let B := ∑ i∈J,b i; let A := ∑ i∈J,a i*b i; let L := (A+1/A)/B
    let t := 1/B; let m := A/B; let V := m^2+t^2
    let x := fun i ↦ if i∈J then t*b i else 0
    let y := fun i ↦ a i*x i/m
    let μ := fun i ↦ if i∈J then A*(L-a i)*b i else 0
    let legal := fun w z : I → ℝ ↦ (∑ i,w i)=1 ∧ (∑ i,z i)=1 ∧
      ∀ i,0≤w i ∧ 0≤z i ∧ (z i=0 → w i=0)
    (∀ i∈J,a i<L) → (∀ i∉J,L<a i) → legal x y ∧ (∑ i,μ i)=1 ∧
      (∀ i,0≤μ i) ∧ ∀ w z,legal w z → V≤∑ i,μ i*bill a b w z i ∧
        ((∀ i,bill a b w z i≤V) ↔ w=x ∧ z=y) := by
  classical
  intro B A L t m V x y μ legal cheap dear
  have hb : 0<B := sum_pos (fun i _ ↦ (pos i).2) nonempty
  have ha : 0<A := sum_pos (fun i _ ↦ mul_pos (pos i).1 (pos i).2) nonempty
  have pm : 0<m := div_pos ha hb; have pt : 0<t := one_div_pos.mpr hb
  have sums (v : I → ℝ) : (∑ i,if i∈J then v i else 0)=∑ i∈J,v i := by simp [sum_ite_mem]
  have sx : (∑ i,x i)=1 := by
    dsimp only [x]; rw [sums,←mul_sum]; change (1/B)*B=1
    exact one_div_mul_cancel hb.ne'
  have ax : (∑ i,a i*x i)=m := by
    simp only [x,mul_ite,mul_zero]
    conv_lhs => enter [2,i]; rw [show a i*(t*b i)=t*(a i*b i) by ring]
    rw [sums,←mul_sum]; change t*A=m; dsimp [t,m]; ring
  have mx : legal x y := by
    refine ⟨sx,?_,?_⟩
    · dsimp only [y]; rw [←sum_div,ax,div_self pm.ne']
    · intro i; have px : 0≤x i := by
        dsimp [x]; split
        · exact (mul_pos pt (pos i).2).le
        · exact le_rfl
      exact ⟨px,div_nonneg (mul_nonneg (pos i).1.le px) pm.le,fun e ↦ by
        dsimp only [y] at e; rcases div_eq_zero_iff.mp e with h|h
        · exact (mul_eq_zero.mp h).resolve_left (pos i).1.ne'
        · exact False.elim (pm.ne' h)⟩
  have muSum : (∑ i,μ i)=1 := by
    dsimp only [μ]; rw [sums]
    conv_lhs => enter [2,i]; rw [show A*(L-a i)*b i=A*L*b i-A*(a i*b i) by ring]
    rw [sum_sub_distrib,←mul_sum,←mul_sum]; change A*L*B-A*A=1; dsimp [L]; field_simp; ring
  have mp i : 0≤μ i := by
    by_cases h : i∈J
    · simpa only [μ,ite_eq_left h] using
        (mul_pos (mul_pos ha (sub_pos.mpr (cheap i h))) (pos i).2).le
    · simp [μ,h]
  have norm : m*L=V := by dsimp [m,L,V,t]; field_simp
  have support i : if i∈J then m*a i+t*μ i/b i=m*L else μ i=0 := by
    by_cases h : i∈J
    · simp only [h,ite_true,μ]; dsimp only [t,m]; field_simp [(pos i).2.ne']; ring
    · simp [μ,h]
  refine ⟨mx,muSum,mp,?_⟩; intro w z ok
  let v := fun i ↦ (a i*w i)^2/z i
  let gap := fun i ↦ v i+μ i*(w i/b i)^2-2*m*L*w i+m^2*z i+t^2*μ i
  have residual i : v i-2*m*a i*w i+m^2*z i=(a i*w i-m*z i)^2/z i := by
    by_cases h : z i=0
    · simp [v,h,(ok.2.2 i).2.2 h]
    · dsimp [v]; field_simp; ring
  have decomp i : gap i=(a i*w i-m*z i)^2/z i+μ i*(w i/b i-t)^2+
      2*w i*(m*a i+t*μ i/b i-m*L) := by dsimp only [gap]; linear_combination residual i
  have coeff i : 0≤m*a i+t*μ i/b i-m*L := by
    by_cases h : i∈J
    · have e := support i; rw [ite_eq_left h] at e; linarith only [e]
    · have e := support i; rw [ite_eq_right h] at e; rw [e]; simp only [mul_zero,zero_div,add_zero]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (dear i h).le pm.le)
  have rn i := div_nonneg (sq_nonneg (a i*w i-m*z i)) (ok.2.2 i).2.1
  have bn i := mul_nonneg (mp i) (sq_nonneg (w i/b i-t))
  have cn i := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) (ok.2.2 i).1) (coeff i)
  have nn i : 0≤gap i := by rw [decomp]; linarith only [rn i,bn i,cn i]
  have ident : (∑ i,gap i)=(∑ i,μ i*bill a b w z i)-V := by
    simp only [gap,bill,mul_add,sum_sub_distrib,sum_add_distrib,←mul_sum,←sum_mul,ok.1,ok.2.1,muSum]
    dsimp only [v]; have value : V=m^2+t^2 := rfl; linear_combination -2*norm-value
  refine ⟨by have z := sum_nonneg (s:=univ) (fun i _ ↦ nn i); rw [ident] at z; linarith,⟨?_,?_⟩⟩
  · intro bound
    have u := sum_le_sum (s:=univ) (fun i _ ↦ mul_le_mul_of_nonneg_left (bound i) (mp i))
    rw [←sum_mul,muSum,one_mul] at u
    have all := (sum_eq_zero_iff_of_nonneg (s:=univ) (fun i _ ↦ nn i)).mp
      (le_antisymm (by rw [ident]; linarith) (sum_nonneg (fun i _ ↦ nn i)))
    have xx i : w i=x i := by
      have e := all i (mem_univ _); rw [decomp] at e; by_cases h : i∈J
      · have p : 0<μ i := by
          simpa only [μ,ite_eq_left h] using
             mul_pos (mul_pos ha (sub_pos.mpr (cheap i h))) (pos i).2
        have z : μ i*(w i/b i-t)^2=0 := by linarith only [e,rn i,bn i,cn i]
        have same := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left p.ne'))
        simpa only [x,ite_eq_left h] using (div_eq_iff (pos i).2.ne').mp same
      · have z : 2*w i*(m*a i+t*μ i/b i-m*L)=0 := by linarith only [e,rn i,bn i,cn i]
        have p : 0<m*a i+t*μ i/b i-m*L := by
          simp only [μ,ite_eq_right h,mul_zero,zero_div,add_zero]
          exact sub_pos.mpr (mul_lt_mul_of_pos_left (dear i h) pm)
        have zero := (mul_eq_zero.mp z).resolve_right p.ne'
        simp only [x,ite_eq_right h]; linarith only [zero]
    refine ⟨funext xx,funext fun i ↦ ?_⟩; have e := all i (mem_univ _); rw [decomp] at e
    have z : (a i*w i-m*z i)^2/z i=0 := by linarith only [e,rn i,bn i,cn i]
    apply (eq_div_iff pm.ne').mpr; rcases div_eq_zero_iff.mp z with zero|zero
    · have b := sub_eq_zero.mp (sq_eq_zero_iff.mp zero); rw [←xx]; linarith only [b]
    · rw [←xx,zero,(ok.2.2 i).2.2 zero]; ring
  · rintro ⟨rfl,rfl⟩ i
    have site j : (a j*x j)^2/y j=m*(a j*x j) := by
      by_cases h : a j*x j=0
      · rw [h]; simp
      · dsimp only [y]; field_simp
    simp_rw [bill,site,←mul_sum,ax]; dsimp only [V]; by_cases h : i∈J
    · simp only [x,ite_eq_left h]; rw [mul_div_cancel_right₀ _ (pos i).2.ne']; nlinarith
    · simp [x,h]; nlinarith only [sq_nonneg t]

end MathlibExt.Probability.SingleBiasJointSamplingDesign
